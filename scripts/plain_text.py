"""Write names, descriptions and values that have LaTeX in them as plain text,
for places that can't show math, such as page titles and the feed."""

import re

SUPERSCRIPTS = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")
SUBSCRIPTS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
SYMBOLS = {r"\mathbb{R}": "ℝ", r"\mathbb{F}": "𝔽", r"\overline{\mathrm{cr}}": "cr", r"\Sigma": "Σ",
           r"\chi": "χ", r"\Lambda": "Λ", r"\Delta": "Δ", r"\times": "×", r"\langle ": "⟨", r" \rangle": "⟩"}

def plain_text(latex: str) -> str:
    """A name with LaTeX in it as plain text, for page titles: R_{3}(3) as
    R₃(3), and \\mathbb{R}^{2} as ℝ²."""
    text = latex.replace("$", "")
    for macro, symbol in SYMBOLS.items():
        text = text.replace(macro, symbol)
    text = re.sub(r"\^\{(\d+)\}", lambda m: m.group(1).translate(SUPERSCRIPTS), text)
    text = re.sub(r"_\{(\d+)\}", lambda m: m.group(1).translate(SUBSCRIPTS), text)
    text = re.sub(r"\s+", " ", text.replace("{", "").replace("}", ""))
    return text.strip()

# Symbols in constants' descriptions and values, beyond those in names
DESCRIPTION_SYMBOLS = {r"\mathbb{C}": "ℂ", r"\approx": "≈", r"\cdot": "·", r"\pi": "π", r"\pm": "±", r"\neq": "≠",
                       r"\geq": "≥", r"\ge": "≥", r"\leq": "≤", r"\infty": "∞", r"\ldots": "…",
                       r"\uparrow": "↑", r"\lambda": "λ", r"\mu": "μ", r"\sin": "sin",
                       r"\lt": "<", r"\gt": ">", r"\to": "→", r"\le": "≤", r"\in": "∈", r"\{": "❴", r"\}": "❵"}

def plain_description(latex: str) -> str | None:
    """A description or value with LaTeX in it as plain text, or None if it
    has LaTeX that this can't convert."""
    text = latex
    for macro, symbol in DESCRIPTION_SYMBOLS.items():
        # Don't match the start of a longer macro, such as \int for \in
        text = re.sub(re.escape(macro) + r"(?![a-zA-Z])", symbol, text)
    text = re.sub(r"\\binom\{(\w+)\}\{(\w+)\}", r"C(\1,\2)", text)
    text = re.sub(r"\\sqrt\{(\w+)\}", r"√\1", text)
    text = re.sub(r"([_^])(\d)", r"\1{\2}", text)
    text = text.replace("_n", "ₙ").replace("_k", "ₖ")
    # Longer exponents in parentheses, innermost first: 2^{3^{2}} as 2^(3²)
    text = re.sub(r"\^\{(\d+)\}", lambda m: m.group(1).translate(SUPERSCRIPTS), text)
    while (nested := re.sub(r"\^\{([^{}]*)\}", r"^(\1)", text)) != text:
        text = nested
    text = plain_text(text).replace("❴", "{").replace("❵", "}")
    text = text.replace("± ", "±")
    # Decimal approximations such as 5.8e+58
    text = re.sub(r"(?<=\d)e([+-]\d+)\b", lambda m: f" × 10{str(int(m.group(1))).translate(SUPERSCRIPTS)}", text)
    return None if "\\" in text else text
