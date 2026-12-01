"""Cages: the fewest vertices of a k-regular graph of girth g."""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..graphs import girth, read_graph_edges


def cage_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.Cage.{name}", [params['k'], params['g'], value]


def cage_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """n(k,g) <= value is witnessed by a k-regular graph of girth g on value
    vertices."""
    n, u, v = read_graph_edges(cert)
    if n != value:
        raise CertificateError(f"Graph has {n} vertices, but n(k,g) <= {value} needs {value}")
    if np.any(np.bincount(np.concatenate([u, v]), minlength=n) != params["k"]):
        raise CertificateError(f"Graph is not {params['k']}-regular")
    # Cycles longer than g aren't looked for, so a girth above g isn't found exactly
    found = girth(n, u, v, limit=params["g"])
    if found < params["g"]:
        raise CertificateError(f"Graph has girth {found}, not {params['g']}")
    if found > params["g"]:
        raise CertificateError(f"Graph has girth more than {params['g']}")


FAMILIES = {
    "cage": Family(
        id_pattern=re.compile(r"cage-(?P<k>\d+)-(?P<g>\d+)"),
        lean_module="LeapsInBounds.Statements.Cage",
        lean_statement=cage_lean_statement,
        check_witness=cage_check_witness,
        witness_bound="upper",
    ),
}
