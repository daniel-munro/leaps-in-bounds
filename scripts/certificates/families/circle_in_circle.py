"""Packing n unit circles in the smallest circle."""

import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..geometry import read_points
from ..values import parse_radical, prime_factors
from ..witness import read_witness_data


def circle_in_circle_lean_statement(params: Mapping[str, int], bound: str, value: int | str) -> tuple[str, list[Any]]:
    name = "RadicalLowerBound" if bound == "lower" else "RadicalUpperBound"
    terms, d = parse_radical(value).lean_args()
    return f"LeapsInBounds.CircleInCircle.{name}", [params['n'], terms, d]


def circle_in_circle_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """The radius R(n) of the smallest circle containing n unit circles with
    disjoint interiors is at most value if there are n centers at distance at
    least 2 from each other, and at most value - 1 from the origin.

    Coordinates are exact sums of rational multiples of square roots, so the
    inequalities, including the equalities where circles touch, are decided
    exactly.
    """
    if cert["witness"].get("format") != "points":
        raise CertificateError("Circle packing witnesses must use format: points")
    big = parse_radical(value)
    if (big - 1).sign() < 0:
        raise CertificateError("The radius must be at least 1")
    points = read_points(read_witness_data(cert))
    if len(points) != params["n"]:
        raise CertificateError(f"Witness has {len(points)} centers, not {params['n']}")
    # Deciding signs takes time exponential in the number of primes
    radicands = {m for x, y in points for m in [*x.terms, *y.terms, *big.terms]}
    if len({p for m in radicands for p in prime_factors(m)}) > 6:
        raise CertificateError("Coordinates can use square roots of at most 6 different primes")
    reach = (big - 1) * (big - 1)
    for i, (x, y) in enumerate(points):
        if (reach - x * x - y * y).sign() < 0:
            raise CertificateError(f"Circle {i + 1} is not inside the circle")
    for i in range(len(points)):
        for j in range(i):
            dx, dy = points[i][0] - points[j][0], points[i][1] - points[j][1]
            if (dx * dx + dy * dy - 4).sign() < 0:
                raise CertificateError(f"Circles {j + 1} and {i + 1} overlap")


FAMILIES = {
    "circle-in-circle": Family(
        id_pattern=re.compile(r"circle-in-circle-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.CircleInCircle",
        lean_statement=circle_in_circle_lean_statement,
        check_witness=circle_in_circle_check_witness,
        witness_bound="upper",
        values="radical",
    ),
}
