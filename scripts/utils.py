"""Utilities for working with mathematical constant values."""

import os
import re
import requests
import hashlib
import time
import truststore
from PIL import Image
import io
from sympy.parsing.latex import parse_latex
from sympy import N, Symbol, pi
from typing import Any, MutableMapping


# Values simple enough to compute without sympy's slow LaTeX parser
DECIMAL_PATTERN = re.compile(r"-?\d+(\.\d+)?")
FRACTION_PATTERN = re.compile(r"\\frac\{(\d+)\}\{(\d+)\}")


class Value:
    """Class representing a mathematical value with multiple representations."""

    MAX_DIGITS = 24

    def __init__(self, latex_expr: str) -> None:
        self.latex = latex_expr
        self.key = latex_expr  # The value as given, for telling values apart
        self.decimal_approx = self._parse_latex_value(latex_expr)
        patterns = [r'\sqrt', r'\frac', r'\over', r'\pi', r'^{', r'_{']
        if isinstance(self.decimal_approx, int) and not latex_expr.isdigit():
            # An integer written as an expression, such as 5 \cdot 12^{6},
            # kept exactly for comparisons, as long integers are
            digits = len(str(self.decimal_approx))
            if digits > self.MAX_DIGITS:
                self.alt_display = f"≈{float(f'{self.decimal_approx:.7g}')}"
            else:
                self.alt_display = f"{self.decimal_approx:,}" if digits > 4 else None
        elif latex_expr.isdigit() and len(latex_expr) > self.MAX_DIGITS:
            # Integers too long to show, such as (mn)! for map folding, are
            # shown rounded, with the exact value kept in decimal_approx
            digits = latex_expr.lstrip('0') or '0'
            self.latex = rf"{{\approx}}{digits[0]}.{digits[1:4]} \times 10^{{{len(digits) - 1}}}"
            self.alt_display = None
        elif any(pattern in latex_expr for pattern in patterns) and self.decimal_approx is not None:
            # Show decimal approximation for expressions that need it
            self.alt_display = f"≈{self.decimal_approx}"
        elif latex_expr.isdigit() and len(latex_expr) > 4:
            # Show formatted integer for large integers
            self.alt_display = f"{int(latex_expr):,}"
        else:
            self.alt_display = None

    def _parse_latex_value(self, latex_str: str) -> float | None:
        """Parse a LaTeX math expression and return a decimal approximation.
        
        Args:
            latex_str: String containing a LaTeX math expression.
            
        Returns:
            Float approximation of the LaTeX expression or None if expression is too large.
        """
        if latex_str.isdigit():
            return int(latex_str)
        
        # Look for deeply nested exponentials that indicate extremely large numbers
        # (or Knuth's up-arrow notation)
        nested_power_count = latex_str.count("^")
        if nested_power_count > 2 or r'\uparrow' in latex_str:
            # print(f"Warning: Skipping potentially too large expression: {latex_str}")
            return None
            
        try:
            # Remove inequality or approximation symbols
            for symbol in [r'\ge', r'\gt', r'\le', r'\lt', r'\approx', r'{\ge}', r'{\gt}', r'{\le}', r'{\lt}', r'{\approx}']:
                while latex_str.startswith(symbol):
                    latex_str = latex_str[len(symbol):]
            
            fraction = FRACTION_PATTERN.fullmatch(latex_str)
            if DECIMAL_PATTERN.fullmatch(latex_str):
                exact = float(latex_str)
            elif fraction:
                try:
                    exact = int(fraction[1]) / int(fraction[2])
                except OverflowError:
                    exact = float('inf')
            else:
                expr = parse_latex(latex_str).subs(Symbol('pi'), pi)  # \pi is read as a symbol
                exact = float(N(expr))
                if ('.' not in latex_str and abs(exact) < 1e300
                        and re.fullmatch(r"[\d\s{}^]*(\\cdot[\d\s{}^]*)*", latex_str)):
                    # Products of powers of integers, such as
                    # 42411 \cdot 5^{6} \cdot 2^{22}, are kept exactly, like
                    # long integers
                    return int(expr.doit())
            decimal_approx = float(f"{exact:.7g}")  # Keep 7 significant digits
            if decimal_approx == float('inf') or decimal_approx == float('-inf'):
                return None
            return decimal_approx
        except Exception as e:
            raise ValueError(f"Error parsing LaTeX expression '{latex_str}': {e}")
        
    def less_than(self, other: "Value") -> bool | None:
        """Check if this value is less than another value."""
        if self.decimal_approx is None or other.decimal_approx is None:
            return None
        return self.decimal_approx < other.decimal_approx
    
    def to_dict(self) -> dict[str, Any]:
        """Convert to dict for YAML serialization."""
        return {
            "latex": self.latex,
            "decimal_approx": self.decimal_approx,
            "alt_display": QuotedString(self.alt_display) if self.alt_display is not None else None
        }
    

# Create a custom string class for values that need quotes. e.g. strings that
# are integers with commas are written without quotes, but jekyll interprets
# them as integers and removes the commas.
class QuotedString(str):
    pass


# Use the OS certificate store so downloads work behind TLS-inspecting proxies
truststore.inject_into_ssl()

USER_AGENT = 'LeapsInBoundsBot/1.0 (https://github.com/daniel-munro/leaps-in-bounds)'


def download_image(url: str, file_extension: str, output_path: str, retries: int = 3) -> None:
    """Download an image from a URL and save it to a file.

    Retries with backoff when rate limited, and raises if the download fails.
    """
    for attempt in range(retries):
        response = requests.get(url, headers={'User-Agent': USER_AGENT}, timeout=30)
        if response.status_code != 429 or attempt == retries - 1:
            break
        wait = int(response.headers.get('Retry-After', 5 * 2 ** attempt))
        print(f"Rate limited, retrying in {wait}s...")
        time.sleep(wait)
    response.raise_for_status()

    # For SVG files, just save as-is
    if file_extension == '.svg':
        with open(output_path, 'wb') as f:
            f.write(response.content)
        return

    # Process raster images
    img = Image.open(io.BytesIO(response.content))

    # Resize if needed (e.g., max height of 800px)
    max_height = 800
    if img.height > max_height:
        ratio = max_height / img.height
        new_size = (int(img.width * ratio), max_height)
        img = img.resize(new_size, Image.LANCZOS)

    # Save with optimization
    img.save(output_path, optimize=True, quality=85)


GENERATED_IMAGES_DIR = 'assets/images/generated'


def process_constant_images(constants: MutableMapping[str, Any]) -> None:
    """Process images for constants.
    
    Downloads images not already cached, optimizes them, and updates constants
    with image paths. Cached images no longer referenced are removed. Images
    with `generated` instead of `source_url` were made by
    scripts/generate_images.py and are used as they are.
    
    Args:
        constants: Dictionary of constants.
    """
    # Create output directory if it doesn't exist
    output_dir = 'assets/images/constants'
    os.makedirs(output_dir, exist_ok=True)
    used_files = set()
    
    # Process each constant with image data
    for constant_id, data in constants.items():
        if not data or 'image' not in data:
            continue
            
        image_data = data['image']
        if 'generated' in image_data:
            generated_path = os.path.join(GENERATED_IMAGES_DIR, image_data.pop('generated'))
            if not os.path.exists(generated_path):
                raise FileNotFoundError(f"Generated image for {constant_id} not found: {generated_path}")
            image_data['path'] = f"/{generated_path}"
            continue
        source_url = image_data['source_url']
        
        # Determine file extension from URL or default to jpg
        file_extension = os.path.splitext(source_url)[1].lower() or '.jpg'
        if file_extension not in ['.jpg', '.jpeg', '.png', '.gif', '.svg']:
            file_extension = '.jpg'  # Default to jpg for unsupported extensions

        # Generate hash of the URL to use in filename
        url_hash = hashlib.md5(source_url.encode()).hexdigest()[:10]  # First 10 chars of hash for brevity
        filename = f"{constant_id}_{url_hash}{file_extension}"
        output_path = os.path.join(output_dir, filename)
        used_files.add(filename)
        
        if not os.path.exists(output_path):
            # Download the image
            print(f"Downloading image for {constant_id} from {source_url}...")
            try:
                download_image(source_url, file_extension, output_path)
            except Exception as e:
                raise RuntimeError(f"Failed to download image for {constant_id} from {source_url}: {e}") from e
        
        # Update the constant with the image path
        image_path = f"/{output_path}"
        constants[constant_id]['image']['path'] = image_path
        
        # Remove source_url from the output as we don't need it in the final data
        del constants[constant_id]['image']['source_url']

    # Remove cached images that no constant references anymore
    for filename in os.listdir(output_dir):
        if filename not in used_files and not filename.startswith('.'):
            print(f"Removing unused image {filename}")
            os.remove(os.path.join(output_dir, filename))
