"""Ternary covering codes: the fewest words of length n over {0, 1, 2} such
that every word is within Hamming distance R of one of them."""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..witness import read_witness_data

# The most words a witness can list
MAX_SEEDS = 10_000_000
# The largest redundancy n - k checked: the checker holds a boolean for each
# of the 3^(n - k) cosets of the linear code
MAX_REDUNDANCY = 16


def ternary_covering_code_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.TernaryCoveringCode.{name}", [params['n'], params['R'], value]


def read_ternary_words(data: str, n: int, what: str = "Codewords") -> np.ndarray:
    """Parse whitespace-separated words of n digits 0, 1 or 2 into an array of
    shape (number of words, n)."""
    words = data.split() if isinstance(data, str) else data
    if len(words) > MAX_SEEDS:
        raise CertificateError(f"Witness has more than {MAX_SEEDS} words")
    out = np.empty((len(words), n), dtype=np.uint8)
    for i, word in enumerate(words):
        if not isinstance(word, str) or len(word) != n or not set(word) <= {"0", "1", "2"}:
            raise CertificateError(f"{what} must be {n} digits 0, 1 or 2, not {str(word)[:40]!r}")
        out[i] = np.frombuffer(word.encode(), dtype=np.uint8) - ord("0")
    return out


def row_reduce(G: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """The reduced row echelon form of G over GF(3), without zero rows, and
    its pivot columns."""
    G = G.astype(np.int64) % 3
    pivots = []
    row = 0
    for col in range(G.shape[1]):
        nonzero = [i for i in range(row, G.shape[0]) if G[i, col]]
        if not nonzero:
            continue
        G[[row, nonzero[0]]] = G[[nonzero[0], row]]
        G[row] = (G[row] * G[row, col]) % 3   # 1 and 2 are their own inverses
        for i in range(G.shape[0]):
            if i != row and G[i, col]:
                G[i] = (G[i] - G[i, col] * G[row]) % 3
        pivots.append(col)
        row += 1
    return G[:row], pivots


def parity_check(G: np.ndarray, n: int) -> tuple[np.ndarray, int]:
    """A parity-check matrix H of the linear code spanned by the rows of G
    over GF(3), with n - k rows, and the code's dimension k: Hx = 0 exactly
    when x is in the code."""
    if G.shape[0] == 0:
        return np.eye(n, dtype=np.int64), 0
    E, pivots = row_reduce(G)
    free = [j for j in range(n) if j not in pivots]
    H = np.zeros((len(free), n), dtype=np.int64)
    for r, j in enumerate(free):
        H[r, j] = 1
        for i, p in enumerate(pivots):
            H[r, p] = (-E[i, j]) % 3
    return H, len(pivots)


def covered_syndromes(syndromes: np.ndarray, columns: np.ndarray, R: int) -> np.ndarray:
    """The syndromes within distance R of the given ones: s + Hx for x of
    weight at most R, which is the R-fold sum of {0} and the multiples of the
    columns of H. Syndromes index an array of shape (3,) * r, and adding a
    vector rolls it along each axis."""
    r = syndromes.shape[1]
    if r == 0:
        return np.ones((), dtype=bool)
    covered = np.zeros((3,) * r, dtype=bool)
    covered[tuple(syndromes.T)] = True
    axes = tuple(range(r))
    for _ in range(R):
        grown = covered.copy()
        for h in columns:
            for a in (1, 2):
                grown |= np.roll(covered, tuple(int(v) for v in (a * h) % 3), axis=axes)
        if np.array_equal(grown, covered):
            break
        covered = grown
    return covered


def ternary_covering_code_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """K3(n, R) <= value is witnessed by value ternary words of length n such
    that every word is within distance R of one of them.

    The words can be listed in full, or as seeds with the generators of a
    linear code L over GF(3) under `linear`, for the union of the cosets of L
    that contain the seeds. With H a parity-check matrix of L, a word y is
    within distance R of the coset c + L exactly when Hy = Hc + Hx for some x
    of weight at most R, so the code covers every word exactly when the
    syndromes Hc of the seeds, plus the sums of at most R multiples of columns
    of H, give every syndrome. With no linear code, H is the identity and the
    syndromes are the words themselves.
    """
    if bound != "upper":
        raise CertificateError("Ternary covering code witnesses can only certify upper bounds")
    witness = cert["witness"]
    if witness.get("format") != "codewords":
        raise CertificateError("Ternary covering code witnesses must use format: codewords")
    n, R = params["n"], params["R"]
    if not 1 <= n <= 64:
        raise CertificateError("Codes must have length from 1 to 64")
    seeds = read_ternary_words(read_witness_data(cert), n)
    if seeds.shape[0] == 0:
        raise CertificateError("Witness has no codewords")
    linear = witness.get("linear", [])
    if not isinstance(linear, list):
        raise CertificateError("linear must be a list of generators")
    G = read_ternary_words(linear, n, "Generators of the linear code")
    H, k = parity_check(G, n)
    if n - k > MAX_REDUNDANCY:
        raise CertificateError(f"The linear code has redundancy {n - k}, more than {MAX_REDUNDANCY}")
    syndromes = (seeds.astype(np.int64) @ H.T) % 3
    distinct = np.unique(syndromes, axis=0)
    if distinct.shape[0] != seeds.shape[0]:
        raise CertificateError("Some seeds are in the same coset of the linear code" if k else "Codewords aren't distinct")
    size = seeds.shape[0] * 3**k
    if size != value:
        raise CertificateError(f"Code has {size} codewords, not {value}")
    covered = covered_syndromes(distinct, H.T, R)
    if not covered.all():
        missing = np.argwhere(~covered)[0]
        raise CertificateError(f"Some words are at distance more than {R} from the code, such as those with syndrome {''.join(map(str, missing))}")


FAMILIES = {
    "ternary-covering-code": Family(
        id_pattern=re.compile(r"ternary-covering-code-(?P<n>\d+)-(?P<R>\d+)"),
        lean_module="LeapsInBounds.Statements.TernaryCoveringCode",
        lean_statement=ternary_covering_code_lean_statement,
        check_witness=ternary_covering_code_check_witness,
        witness_bound="upper",
    ),
}
