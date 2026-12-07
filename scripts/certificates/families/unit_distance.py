"""The Erdős unit distance problem: pairs at distance 1 among n points in the plane."""

import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..geometry import read_points
from ..witness import read_witness_data


def unit_distance_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.UnitDistance.{name}", [params['n'], value]


def unit_distance_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """u(n) >= value is witnessed by n distinct points in the plane with at
    least value pairs at distance exactly 1. Squared distances are compared
    with 1 exactly."""
    if bound != "lower":
        raise CertificateError("Unit distance witnesses can only certify lower bounds")
    if cert["witness"].get("format") != "points":
        raise CertificateError("Unit distance witnesses must use format: points")
    points = read_points(read_witness_data(cert))
    n = params["n"]
    if len(points) != n:
        raise CertificateError(f"Witness has {len(points)} points, not {n}")
    if len(set(points)) != n:
        raise CertificateError("Points aren't distinct")
    pairs = 0
    for i in range(n):
        xi, yi = points[i]
        for j in range(i + 1, n):
            dx, dy = xi - points[j][0], yi - points[j][1]
            if dx * dx + dy * dy == 1:
                pairs += 1
    if pairs < value:
        raise CertificateError(f"Points have {pairs} pairs at distance 1, fewer than {value}")


FAMILIES = {
    "unit-distance": Family(
        id_pattern=re.compile(r"unit-distance-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.UnitDistance",
        lean_statement=unit_distance_lean_statement,
        check_witness=unit_distance_check_witness,
        witness_bound="lower",
    ),
}
