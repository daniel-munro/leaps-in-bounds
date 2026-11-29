"""Equiangular lines in d dimensions."""

import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..graphs import read_graph


def equiangular_lines_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.EquiangularLines.{name}", [params['d'], value]


def psd_rank(matrix: list[list[int]]) -> int | None:
    """The rank of a symmetric integer matrix if it's positive semidefinite,
    and otherwise None, computed exactly.

    Fraction-free symmetric (Bareiss) elimination with diagonal pivots: after
    each step the remaining block is the Schur complement times the last pivot,
    a principal minor, which is positive while the matrix is positive
    semidefinite, so it has the same signs. A positive semidefinite matrix has
    no negative diagonal entry, and a zero diagonal entry only in a zero row,
    so when no positive diagonal entry is left, the remaining block must be
    zero, and the rank is the number of pivots taken.
    """
    a = [row[:] for row in matrix]
    rest = list(range(len(a)))
    previous = 1
    rank = 0
    while rest:
        if any(a[i][i] < 0 for i in rest):
            return None
        p = next((i for i in rest if a[i][i] > 0), None)
        if p is None:
            return rank if all(a[i][j] == 0 for i in rest for j in rest) else None
        rest.remove(p)
        pivot = a[p][p]
        row_p = a[p]
        for i in rest:
            row_i = a[i]
            api = row_p[i]
            for j in rest:
                if j >= i:
                    v = (pivot * row_i[j] - api * row_p[j]) // previous
                    row_i[j] = v
                    a[j][i] = v
        previous = pivot
        rank += 1
    return rank


def equiangular_lines_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """N(d) >= value is witnessed by a graph on value vertices and an integer
    lambda >= 2, such that lambda * I + S is positive semidefinite of rank at
    most d, where S is the graph's Seidel matrix: 0 on the diagonal, -1 for
    adjacent vertices and +1 for nonadjacent ones.

    Then (I + S / lambda) is the Gram matrix of value unit vectors in R^d whose
    inner products are all +-1/lambda, spanning equiangular lines at angle
    arccos(1/lambda), which are distinct since 1/lambda < 1.
    """
    lam = cert["witness"].get("lambda")
    if not isinstance(lam, int) or isinstance(lam, bool) or lam < 2:
        raise CertificateError("Equiangular lines witnesses need lambda: an integer at least 2")
    adj = read_graph(cert)
    n = len(adj)
    if n != value:
        raise CertificateError(f"Graph has {n} vertices, not {value}")
    matrix = [[lam if i == j else (-1 if adj[i] >> j & 1 else 1) for j in range(n)] for i in range(n)]
    rank = psd_rank(matrix)
    if rank is None:
        raise CertificateError(f"{lam} I + S is not positive semidefinite (S has an eigenvalue below -{lam})")
    if rank > params["d"]:
        raise CertificateError(f"{lam} I + S has rank {rank}, more than {params['d']}")


FAMILIES = {
    "equiangular-lines": Family(
        id_pattern=re.compile(r"equiangular-lines-(?P<d>\d+)"),
        lean_module="LeapsInBounds.Statements.EquiangularLines",
        lean_statement=equiangular_lines_lean_statement,
        check_witness=equiangular_lines_check_witness,
        witness_bound="lower",
    ),
}
