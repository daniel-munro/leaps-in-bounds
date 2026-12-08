"""Binary non-overlapping codes: the most binary words of length n such that
no nonempty proper prefix of a word is a suffix of a word, the same word or
another."""

import itertools
import re
from typing import Any, Iterator, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..streaming import merge_distinct, sorted_distinct
from ..witness import witness_lines

# The most codewords a witness can have
MAX_CODEWORDS = 250_000_000

# Lines read at a time, and suffixes looked up at a time
BATCH_ROWS = 1_000_000
CHUNK = 10_000_000


def nonoverlapping_code_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.NonOverlappingCode.{name}", [params["n"], value]


def parse_words(lines: list[str], n: int) -> np.ndarray:
    """Whitespace-separated words of n digits 0 or 1, as integers whose most
    significant of n bits is the first coordinate."""
    tokens = " ".join(lines).split()
    if not tokens:
        return np.zeros(0, dtype=np.uint64)
    bad = next((t for t in tokens if len(t) != n), None)
    digits = np.frombuffer("".join(tokens).encode("ascii", "replace"), dtype=np.uint8) - np.uint8(48)
    if bad is not None or (digits > 1).any():
        bad = bad or next(t for t in tokens if not set(t) <= {"0", "1"})
        raise CertificateError(f"Codewords must be {n} digits 0 or 1, not {bad[:40]!r}")
    weights = np.uint64(1) << np.arange(n - 1, -1, -1, dtype=np.uint64)
    return digits.reshape(-1, n).astype(np.uint64) @ weights


def read_code(lines: Iterator[str], n: int) -> tuple[int, np.ndarray]:
    """The number of codewords listed, and the distinct ones, sorted. The
    witness is read as a stream, so a generator can print it."""
    total = 0
    distinct = np.zeros(0, dtype=np.uint64)
    pending: list[np.ndarray] = []
    pending_size = 0
    while batch := list(itertools.islice(lines, BATCH_ROWS)):
        words = parse_words(batch, n)
        total += len(words)
        if total > MAX_CODEWORDS:
            raise CertificateError(f"Witness has more than {MAX_CODEWORDS} codewords")
        pending.append(words)
        pending_size += len(words)
        if pending_size >= max(CHUNK, len(distinct)):
            distinct = merge_distinct(distinct, pending)
            pending, pending_size = [], 0
    return total, merge_distinct(distinct, pending)


def first_overlap(code: np.ndarray, n: int) -> tuple[int, int] | None:
    """A length l with 0 < l < n and a word of length l that is a prefix of a
    codeword and a suffix of a codeword, if any, with the codewords sorted."""
    for l in range(1, n):
        prefixes = sorted_distinct(code >> np.uint64(n - l))
        mask = np.uint64((1 << l) - 1)
        for start in range(0, len(code), CHUNK):
            suffixes = code[start:start + CHUNK] & mask
            found = np.searchsorted(prefixes, suffixes)
            found[found == len(prefixes)] = 0
            hits = prefixes[found] == suffixes
            if hits.any():
                return l, int(suffixes[hits.argmax()])
    return None


def nonoverlapping_code_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """S(n) >= value is witnessed by value distinct binary words of length n,
    none of whose nonempty proper prefixes is a suffix of any of them.

    For each length l from 1 to n - 1, the checker sorts the prefixes of length
    l of the codewords and looks up each codeword's suffix of length l among
    them.
    """
    if bound != "lower":
        raise CertificateError("Non-overlapping code witnesses can only certify lower bounds")
    if cert["witness"].get("format") != "codewords":
        raise CertificateError("Non-overlapping code witnesses must use format: codewords")
    n = params["n"]
    if not 2 <= n <= 64:
        raise CertificateError("Codes must have length from 2 to 64")
    total, code = read_code(witness_lines(cert), n)
    if len(code) != total:
        raise CertificateError("Codewords aren't distinct")
    if total != value:
        raise CertificateError(f"Code has {total} codewords, not {value}")
    overlap = first_overlap(code, n)
    if overlap is not None:
        l, word = overlap
        raise CertificateError(f"{word:0{l}b} is a prefix of a codeword and a suffix of a codeword")


FAMILIES = {
    "binary-nonoverlapping-code": Family(
        id_pattern=re.compile(r"binary-nonoverlapping-code-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.NonOverlappingCode",
        lean_statement=nonoverlapping_code_lean_statement,
        check_witness=nonoverlapping_code_check_witness,
        witness_bound="lower",
    ),
}
