"""Zarankiewicz numbers z(n; t): the most 1s in an n x n 0-1 matrix with no
t x t submatrix of 1s."""

import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..witness import read_witness_data


def zarankiewicz_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.Zarankiewicz.{name}", [params["n"], params["t"], value]


def read_matrix(data: str, n: int) -> list[int]:
    """n rows of n digits 0 or 1, separated by whitespace, as bitmasks of the
    columns holding a 1."""
    rows = data.split()
    if len(rows) != n:
        raise CertificateError(f"Matrix has {len(rows)} rows, not {n}")
    masks = []
    for i, row in enumerate(rows):
        if len(row) != n or not set(row) <= {"0", "1"}:
            raise CertificateError(f"Row {i} must be {n} digits 0 or 1, not {row[:40]!r}")
        masks.append(int(row[::-1], 2))
    return masks


def all_ones_rows(masks: list[int], t: int) -> tuple[int, ...] | None:
    """t rows with at least t columns holding a 1 in all of them, if any:
    rows chosen in increasing order, keeping the columns they share, and
    abandoning a choice once fewer than t columns remain."""
    n = len(masks)

    def extend(chosen: tuple[int, ...], common: int, start: int) -> tuple[int, ...] | None:
        if len(chosen) == t:
            return chosen
        for i in range(start, n - (t - len(chosen)) + 1):
            shared = common & masks[i]
            if shared.bit_count() >= t:
                found = extend(chosen + (i,), shared, i + 1)
                if found is not None:
                    return found
        return None

    return extend((), (1 << n) - 1, 0)


def zarankiewicz_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """z(n; t) >= value is witnessed by an n x n matrix of 0s and 1s with
    exactly value 1s and no t x t submatrix of 1s."""
    if bound != "lower":
        raise CertificateError("Zarankiewicz witnesses can only certify lower bounds")
    if cert["witness"].get("format") != "matrix":
        raise CertificateError("Zarankiewicz witnesses must use format: matrix")
    n, t = params["n"], params["t"]
    if not 1 <= t <= n <= 128:
        raise CertificateError("Matrices must have from t to 128 rows")
    masks = read_matrix(read_witness_data(cert), n)
    ones = sum(m.bit_count() for m in masks)
    if ones != value:
        raise CertificateError(f"Matrix has {ones} ones, not {value}")
    rows = all_ones_rows(masks, t)
    if rows is not None:
        raise CertificateError(f"Rows {', '.join(map(str, rows))} share {t} columns of 1s")


FAMILIES = {
    "zarankiewicz": Family(
        id_pattern=re.compile(r"zarankiewicz-(?P<n>\d+)-(?P<t>\d+)"),
        lean_module="LeapsInBounds.Statements.Zarankiewicz",
        lean_statement=zarankiewicz_lean_statement,
        check_witness=zarankiewicz_check_witness,
        witness_bound="lower",
    ),
}
