"""Read witnesses: inline data or files here, possibly compressed."""

import lzma
import pathlib
import zlib
from typing import Any, Iterator, Mapping

import numpy as np

from .errors import CertificateError


# Witness files can be compressed with gzip or xz, by their extension, up to
# this many bytes uncompressed
COMPRESSED_SUFFIXES = [".gz", ".xz"]
MAX_UNCOMPRESSED_BYTES = 200_000_000

# Symbols for colorings and strings with more than 10 colors or symbols
BASE36 = "0123456789abcdefghijklmnopqrstuvwxyz"

# The ASCII characters that str.split() treats as whitespace
ASCII_WHITESPACE = b" \t\n\r\x0b\x0c\x1c\x1d\x1e\x1f"


def read_witness_file(cert: Mapping[str, Any]) -> bytes:
    """The bytes of a witness file here, decompressed if it ends in .gz or .xz,
    or the output of a generator witness that has been run (see generator.py)."""
    witness = cert["witness"]
    if "generated" in witness:
        return witness["generated"].read()
    if witness.get("format") == "generator":
        raise CertificateError(f"{cert['id']}: the witness is a generator, which has to be run to read it")
    if "file" in witness:
        path = pathlib.Path(cert["path"]).parent / witness["file"]
        data = path.read_bytes()
        if path.suffix in COMPRESSED_SUFFIXES:
            data = decompress(data, path.suffix, f"{cert['id']}: {path}")
        return data
    if "url" in witness:
        raise CertificateError(f"{cert['id']}: the witness is only linked, at {witness['url']}, so it can't be checked here")
    raise CertificateError(f"{cert['id']}: witness needs 'file' or 'url'")


def read_witness_data(cert: Mapping[str, Any]) -> str:
    """The witness as text: inline data, a file here, decompressed if it ends
    in .gz or .xz, or the output of a generator. A format can instead define
    its inline data as a mapping, as cayley-metacyclic does, and read it
    itself; this refuses such a witness rather than passing it on as text."""
    if "data" in cert["witness"]:
        data = cert["witness"]["data"]
        if not isinstance(data, str):
            raise CertificateError(f"{cert['id']}: inline witness data must be text, not {type(data).__name__}")
        return data
    try:
        return read_witness_file(cert).decode("ascii")
    except UnicodeDecodeError:
        witness = cert["witness"]
        what = "the generator's output" if "generated" in witness else f"witness file {witness['file']}"
        raise CertificateError(f"{cert['id']}: {what} isn't ASCII text")


def witness_lines(cert: Mapping[str, Any]) -> Iterator[str]:
    """The witness as text, line by line, without line endings. A generator's
    output is read as a stream, so it can be any size."""
    if "generated" in cert["witness"]:
        return cert["witness"]["generated"].lines()
    return iter(read_witness_data(cert).splitlines())


def witness_chunks(cert: Mapping[str, Any]) -> Iterator[bytes]:
    """The witness as bytes, in chunks. A generator's output is read as a
    stream, so it can be any size; other witnesses come in one chunk."""
    if "generated" in cert["witness"]:
        return cert["witness"]["generated"].chunks()
    return iter([read_witness_data(cert).encode("ascii")])


def decompress(data: bytes, suffix: str, name: str) -> bytes:
    """Decompress gzip (.gz) or xz (.xz) data, refusing more than
    MAX_UNCOMPRESSED_BYTES."""
    decompressor = zlib.decompressobj(wbits=31) if suffix == ".gz" else lzma.LZMADecompressor()
    try:
        out = decompressor.decompress(data, MAX_UNCOMPRESSED_BYTES + 1)
    except (zlib.error, lzma.LZMAError) as e:
        raise CertificateError(f"{name}: can't decompress: {e}")
    complete = decompressor.eof
    if len(out) > MAX_UNCOMPRESSED_BYTES:
        raise CertificateError(f"{name}: more than {MAX_UNCOMPRESSED_BYTES} bytes uncompressed")
    if not complete or decompressor.unused_data:
        raise CertificateError(f"{name}: isn't a single complete {suffix} stream")
    return out


def read_symbols(cert: Mapping[str, Any], symbols: str, what: str) -> str:
    """Read a witness written one symbol per item, ignoring whitespace and
    case, and check that it only uses the given symbols."""
    text = "".join(read_witness_data(cert).split()).lower()
    if not set(text) <= set(symbols):
        raise CertificateError(f"{what} must use the symbols {symbols[0]} to {symbols[-1]}")
    return text


def read_symbol_chunks(cert: Mapping[str, Any], symbols: str, what: str) -> Iterator[np.ndarray]:
    """Read a witness as read_symbols does, but as a stream (see
    witness_chunks): arrays of each symbol's index in symbols."""
    index = np.full(256, 255, dtype=np.uint8)
    for i, symbol in enumerate(symbols):
        index[ord(symbol)] = index[ord(symbol.upper())] = i
    index[np.frombuffer(ASCII_WHITESPACE, dtype=np.uint8)] = 254
    for chunk in witness_chunks(cert):
        values = index[np.frombuffer(chunk, dtype=np.uint8)]
        values = values[values != 254]
        if (values == 255).any():
            raise CertificateError(f"{what} must use the symbols {symbols[0]} to {symbols[-1]}")
        if len(values):
            yield values


def check_coloring_format(cert: Mapping[str, Any], colors: int) -> None:
    if cert["witness"].get("format") != "coloring":
        raise CertificateError("Witness must use format: coloring")
    if not 1 <= colors <= len(BASE36):
        raise CertificateError(f"Colorings can have at most {len(BASE36)} colors")


def read_coloring(cert: Mapping[str, Any], colors: int) -> str:
    """Read a coloring with the given number of colors, written in base 36:
    0 to 9, then a to z."""
    check_coloring_format(cert, colors)
    return read_symbols(cert, BASE36[:colors], "Coloring")


def read_coloring_chunks(cert: Mapping[str, Any], colors: int) -> Iterator[np.ndarray]:
    """Read a coloring as read_coloring does, but as a stream of arrays of
    colors, 0 to colors - 1 (see read_symbol_chunks)."""
    check_coloring_format(cert, colors)
    return read_symbol_chunks(cert, BASE36[:colors], "Coloring")
