"""Van der Waerden numbers W(r, k)."""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..witness import read_coloring


def van_der_waerden_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.VanDerWaerden.{name}", [params['r'], params['k'], value]


def has_monochromatic_ap(colors: str, k: int) -> bool:
    """Check whether a coloring (one character per integer) has a
    monochromatic arithmetic progression of length k."""
    n = len(colors)
    for color in set(colors):
        mask = sum(1 << i for i, c in enumerate(colors) if c == color)
        for d in range(1, (n - 1) // (k - 1) + 1):
            ap_starts = mask
            for i in range(1, k):
                ap_starts &= mask >> (i * d)
            if ap_starts:
                return True
    return False


def has_cyclic_ap(members: np.ndarray, k: int) -> bool:
    """Whether a subset of Z_q, given as a boolean array of length q, contains
    a k-term progression a, a + d, ..., a + (k - 1) d mod q with d not 0 mod q
    (its terms may repeat). Progressions with difference -d are those with
    difference d reversed, so d up to q / 2 suffices."""
    q = len(members)
    doubled = np.concatenate([members, members])
    for d in range(1, q // 2 + 1):
        starts = members.copy()
        for i in range(1, k):
            shift = i * d % q
            starts &= doubled[shift:shift + q]
            if not starts.any():
                break
        else:
            return True
    return False


def canonical_form(column: np.ndarray) -> bytes:
    """A sequence of colors relabeled in order of first appearance, so that
    two sequences get the same form exactly when one is the other with the
    colors renamed injectively."""
    values, first = np.unique(column, return_index=True)
    relabel = np.zeros(256, dtype=np.uint8)
    relabel[values[np.argsort(first)]] = np.arange(len(values), dtype=np.uint8)
    return relabel[column].tobytes()


def has_monochromatic_ap_by_modulus(colors: str, k: int, q: int) -> bool:
    """Check a coloring of 0, ..., N - 1 for a monochromatic k-term progression
    by its structure modulo q, much faster than checking every progression
    when the coloring is built from a block of length q and a shorter base
    sequence, as in product constructions. Column u is the sequence of colors
    of u, u + q, u + 2q, ..., and A_c is the set of residues u mod q whose
    column uses color c. There is no monochromatic progression x_0 + i D
    (i < k, D >= 1) if:

    1. for each color c, A_c contains no k-term progression in Z_q with
       nonzero difference: if q doesn't divide D, the residues of a
       progression of color c would be one, lying in A_c; and
    2. no column has a monochromatic k-term progression: if q divides D,
       the progression lies in one column. Columns shorter than k need no
       check. Others are reduced to their canonical forms, and a form that is
       a prefix of another (column lengths differ by at most one) needs no
       check of its own. The rest are checked progression by progression.

    Returns True only if a monochromatic progression exists. Raises
    CertificateError if the coloring doesn't have this structure, so that the
    check can't be done this way."""
    n = len(colors)
    if not 2 <= q <= n:
        raise CertificateError(f"modulus must be from 2 to the length of the coloring, {n}")
    a = np.frombuffer(colors.encode("ascii"), dtype=np.uint8)
    columns = [a[u::q] for u in range(q)]

    # 1. The colors used in each column, as a q x (colors) table
    symbols = np.unique(a)
    used = np.zeros((len(symbols), q), dtype=bool)
    for u, column in enumerate(columns):
        used[np.searchsorted(symbols, np.unique(column)), u] = True
    for i, symbol in enumerate(symbols):
        if used[i].all():
            raise CertificateError(
                f"Color {chr(symbol)} appears in every residue class mod {q}, so the coloring "
                f"doesn't have the structure for checking by modulus")
        if has_cyclic_ap(used[i], k):
            raise CertificateError(
                f"The residues mod {q} where color {chr(symbol)} appears contain a {k}-term "
                f"progression, so the coloring can't be checked by modulus {q}")

    # 2. Columns, up to renaming colors
    forms = {canonical_form(column) for column in columns if len(column) >= k}
    longest = max((len(form) for form in forms), default=0)
    long_forms = {form for form in forms if len(form) == longest}
    for form in forms:
        if len(form) < longest and form in {f[:len(form)] for f in long_forms}:
            continue
        if has_monochromatic_ap(form.decode("latin-1"), k):
            return True
    return False


def van_der_waerden_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """W(r,k) >= value is witnessed by an r-coloring of value - 1 consecutive
    integers with no monochromatic arithmetic progression of length k. With
    `modulus: q`, the coloring is checked by its structure mod q (see
    has_monochromatic_ap_by_modulus)."""
    r, k = params["r"], params["k"]
    if k < 2:
        raise CertificateError("Van der Waerden witnesses need k >= 2")
    colors = read_coloring(cert, r)
    if len(colors) != value - 1:
        raise CertificateError(f"Coloring has {len(colors)} integers, but W(r,k) >= {value} needs {value - 1}")
    modulus = cert["witness"].get("modulus")
    if modulus is not None:
        if not isinstance(modulus, int) or isinstance(modulus, bool):
            raise CertificateError("modulus must be an integer")
        found = has_monochromatic_ap_by_modulus(colors, k, modulus)
    else:
        found = has_monochromatic_ap(colors, k)
    if found:
        raise CertificateError(f"Coloring has a monochromatic arithmetic progression of length {k}")


FAMILIES = {
    "van-der-waerden": Family(
        id_pattern=re.compile(r"van-der-waerden-(?P<r>\d+)-(?P<k>\d+)"),
        lean_module="LeapsInBounds.Statements.VanDerWaerden",
        lean_statement=van_der_waerden_lean_statement,
        check_witness=van_der_waerden_check_witness,
        witness_bound="lower",
    ),
}
