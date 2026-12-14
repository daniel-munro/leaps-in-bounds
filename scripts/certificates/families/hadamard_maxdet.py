"""Hadamard's maximal determinant problem."""

import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..witness import read_witness_data


def hadamard_maxdet_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.HadamardMaxdet.{name}", [params['n'], value]


def determinant(rows: list[list[int]]) -> int:
    """The exact determinant of an integer matrix, by Bareiss's fraction-free
    elimination."""
    a = [row[:] for row in rows]
    n = len(a)
    sign, prev = 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1] if n else 1


def hadamard_maxdet_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """D(n) >= value is witnessed by an n x n matrix with entries +1 and -1,
    written as n rows of n characters + and -, whose determinant is at least
    value in absolute value."""
    if cert["witness"].get("format") != "matrix":
        raise CertificateError("Hadamard maximal determinant witnesses must use format: matrix")
    n = params["n"]
    rows = read_witness_data(cert).split()
    if len(rows) != n:
        raise CertificateError(f"Matrix has {len(rows)} rows, not {n}")
    for i, row in enumerate(rows):
        if len(row) != n or set(row) - {"+", "-"}:
            raise CertificateError(f"Row {i + 1} isn't {n} characters + and -")
    d = abs(determinant([[1 if c == "+" else -1 for c in row] for row in rows]))
    if d < value:
        raise CertificateError(f"The matrix has determinant ±{d}, less than {value}")


FAMILIES = {
    "hadamard-maxdet": Family(
        id_pattern=re.compile(r"hadamard-maxdet-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.HadamardMaxdet",
        lean_statement=hadamard_maxdet_lean_statement,
        check_witness=hadamard_maxdet_check_witness,
        witness_bound="lower",
    ),
}
