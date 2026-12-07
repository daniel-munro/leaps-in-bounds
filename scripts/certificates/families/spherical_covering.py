"""Covering a sphere with equal caps: n caps of the smallest angular radius."""

import itertools
import re
from fractions import Fraction
from typing import Any, Mapping, Sequence

from ..errors import CertificateError
from ..family import Family
from ..values import parse_radical
from ..witness import read_witness_data
from .tammes import cosine_interval, read_rational_vectors

Vector = tuple[Fraction, Fraction, Fraction]


def spherical_covering_lean_statement(params: Mapping[str, int], bound: str, value: int | str) -> tuple[str, list[Any]]:
    name = "RadicalLowerBound" if bound == "lower" else "RadicalUpperBound"
    terms, d = parse_radical(value).lean_args()
    return f"LeapsInBounds.SphericalCovering.{name}", [params['n'], terms, d]


def sub(u: Vector, v: Vector) -> Vector:
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def dot(u: Vector, v: Vector) -> Fraction:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross(u: Vector, v: Vector) -> Vector:
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def hull_faces(points: Sequence[Vector]) -> list[tuple[int, int, int, Vector, Fraction]] | None:
    """The triangles of three points whose plane supports the points' convex
    hull, as (i, j, k, normal, offset): normal·p <= offset for every point p,
    with equality at points i, j and k. Every face of the hull is the union of
    such triangles. None if the points are coplanar, when the hull has no
    faces."""
    faces = []
    for i, j, k in itertools.combinations(range(len(points)), 3):
        normal = cross(sub(points[j], points[i]), sub(points[k], points[i]))
        if normal == (0, 0, 0):
            continue
        offset = dot(normal, points[i])
        heights = [dot(normal, p) - offset for p in points]
        if all(h <= 0 for h in heights):
            faces.append((i, j, k, normal, offset))
        elif all(h >= 0 for h in heights):
            faces.append((i, j, k, tuple(-c for c in normal), -offset))
        else:
            continue
        if all(h == 0 for h in heights):
            return None
    return faces or None


def origin_in_hull(points: Sequence[Vector]) -> bool:
    """Whether the origin is in the convex hull of the points (which lie on
    the unit sphere), exactly."""
    faces = hull_faces(points)
    if faces is not None:
        return all(offset >= 0 for *_, offset in faces)
    # The points are coplanar, so by Carathéodory's theorem the origin is in
    # their hull if and only if it's in the hull of two or three of them.
    # Points on the unit sphere are nonzero, so two must be antipodal.
    for p, q in itertools.combinations(points, 2):
        if cross(p, q) == (0, 0, 0) and dot(p, q) < 0:
            return True
    for p, q, r in itertools.combinations(points, 3):
        # The origin is in the triangle pqr if it's in its plane and on the
        # same side of each edge as the third vertex
        normal = cross(sub(q, p), sub(r, p))
        if normal == (0, 0, 0) or dot(normal, p) != 0:
            continue
        if all(dot(cross(sub(b, a), sub((0, 0, 0), a)), normal) >= 0 for a, b in ((p, q), (q, r), (r, p))):
            return True
    return False


def spherical_covering_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """r(n) <= a (in degrees) is witnessed by n points on the unit sphere, with
    rational coordinates, such that the caps of angular radius a around them
    cover the sphere.

    For a < 90, the caps cover the sphere if the origin is inside the points'
    convex hull and every face of the hull, in a plane normal·x = offset with
    offset > 0, has offset / |normal| >= cos(a°). A point u of the sphere lies
    in the cone over some face: t·u is in the face for t = offset / normal·u
    >= offset / |normal|, and t·u is a convex combination of the face's
    vertices p, so t = u·(t·u) <= max u·p, and u is within a° of one of them.
    (offset / |normal| is the cosine of the angular radius of the face's
    circumcircle, so this is also necessary.) For a >= 90, it's enough that
    the origin is in the hull, so that u·p >= 0 for some p.

    The comparisons with cos(a°) are exact, using rational bounds on it for a
    rational. A configuration whose covering radius is exactly a can't be
    decided this way where cos(a°) is irrational, so the bound has to be
    rounded up a little.
    """
    if cert["witness"].get("format") != "vectors":
        raise CertificateError("Spherical covering witnesses must use format: vectors")
    a = parse_radical(value)
    if set(a.terms) - {1}:
        raise CertificateError("The angle must be a rational number of degrees")
    a = a.terms.get(1, Fraction(0))
    if not 0 < a <= 180:
        raise CertificateError("The angle must be more than 0 and at most 180 degrees")
    points = read_rational_vectors(read_witness_data(cert))
    if len(points) != params["n"]:
        raise CertificateError(f"Witness has {len(points)} points, not {params['n']}")
    for i, p in enumerate(points):
        if dot(p, p) != 1:
            raise CertificateError(f"Point {i + 1} isn't exactly on the unit sphere (x² + y² + z² = {float(dot(p, p))})")
    if a >= 90:
        if not origin_in_hull(points):
            raise CertificateError("The origin isn't in the convex hull of the points, which the checker needs for angles of 90 degrees or more")
        return
    faces = hull_faces(points)
    if faces is None:
        raise CertificateError("The points are coplanar, so caps of less than 90 degrees don't cover the sphere")
    lo, hi = cosine_interval(a)
    for i, j, k, normal, offset in faces:
        name = f"The face of the convex hull through points {i + 1}, {j + 1} and {k + 1}"
        if offset <= 0:
            raise CertificateError(f"{name} has the origin on or outside its plane, so the points lie in a closed hemisphere and caps of less than 90 degrees don't cover the sphere")
        norm2 = dot(normal, normal)
        if offset * offset >= hi * hi * norm2:
            continue  # cos(a°) <= hi <= offset / |normal|
        if offset * offset < lo * lo * norm2:
            raise CertificateError(f"{name} has a circumcircle of angular radius more than {value} degrees, so the caps miss its center")
        raise CertificateError(f"{name} has a circumcircle of angular radius too close to {value} degrees to decide (try rounding the angle up)")


FAMILIES = {
    "spherical-covering": Family(
        id_pattern=re.compile(r"spherical-covering-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.SphericalCovering",
        lean_statement=spherical_covering_lean_statement,
        check_witness=spherical_covering_check_witness,
        witness_bound="upper",
        values="radical",
    ),
}
