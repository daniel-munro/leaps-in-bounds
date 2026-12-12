"""Erdős's minimum overlap problem."""

import math
import re
from fractions import Fraction
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..values import Radical, parse_radical
from ..witness import read_witness_data


def minimum_overlap_lean_statement(params: Mapping[str, int], bound: str, value: int | str) -> tuple[str, list[Any]]:
    name = "RadicalLowerBound" if bound == "lower" else "RadicalUpperBound"
    terms, d = parse_radical(value).lean_args()
    return f"LeapsInBounds.MinimumOverlap.{name}", [terms, d]


def read_steps(data: str) -> list[Fraction]:
    """Step heights separated by whitespace or commas, each an integer, a
    decimal or a fraction a/b."""
    heights = []
    for token in re.split(r"[\s,]+", data.strip()):
        if not token:
            continue
        try:
            heights.append(Fraction(token))
        except (ValueError, ZeroDivisionError):
            raise CertificateError(f"Can't read step height {token!r} as a rational number")
    return heights


def max_overlap(heights: list[Fraction]) -> Fraction:
    """The largest overlap, over all shifts, of the step function with these
    heights on N equal steps of [0, 2].

    h and g = 1_{[0, 2]} - h are steps on the same grid, of width w = 2 / N, so
    their correlation ∫ h(t) g(t + s) dt is linear in s between multiples of w,
    and 0 for |s| >= 2. Its largest value is at a shift s = j w, where it's
    w ∑_i h_i (1 - h_{i+j}), over 0 <= i, i + j < N. With the heights as
    integers H_i over a common denominator D, that's
    w (D ∑_i H_i - ∑_i H_i H_{i+j}) / D², and the sums ∑_i H_i H_{i+j} are the
    coefficients of one product of integers that encode the H_i in blocks of
    bits (Kronecker substitution), computed exactly.
    """
    n = len(heights)
    d = math.lcm(*(h.denominator for h in heights))
    ints = [h.numerator * (d // h.denominator) for h in heights]
    bits = (n * d * d).bit_length() + 1
    forward = sum(x << (bits * i) for i, x in enumerate(ints))
    backward = sum(x << (bits * (n - 1 - i)) for i, x in enumerate(ints))
    product = forward * backward
    mask = (1 << bits) - 1
    # Coefficient n - 1 + j of the product is ∑_i H_{i+j} H_i.
    prefix = [0]
    for x in ints:
        prefix.append(prefix[-1] + x)
    best = None
    for j in range(-(n - 1), n):
        cross = (product >> (bits * (n - 1 + j))) & mask
        lo, hi = max(0, -j), min(n, n - j)   # 0 <= i, i + j < n
        total = d * (prefix[hi] - prefix[lo]) - cross
        if best is None or total > best:
            best = total
    return Fraction(2 * best, n * d * d)


def minimum_overlap_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """μ <= a is witnessed by a step function h on N equal steps of [0, 2],
    with rational heights in [0, 1] and integral 1 (heights summing to N / 2),
    whose overlap ∫ h(t) (1_{[0, 2]}(t + s) - h(t + s)) dt is at most a at
    every shift s, computed exactly."""
    if cert["witness"].get("format") != "steps":
        raise CertificateError("Minimum overlap witnesses must use format: steps")
    heights = read_steps(read_witness_data(cert))
    if not heights:
        raise CertificateError("Witness has no steps")
    for i, h in enumerate(heights):
        if not 0 <= h <= 1:
            raise CertificateError(f"Step {i + 1} has height {h}, outside [0, 1]")
    total = sum(heights)
    if 2 * total != len(heights):
        raise CertificateError(f"The heights sum to {total}, not {Fraction(len(heights), 2)}, so the integral isn't 1")
    overlap = max_overlap(heights)
    if (parse_radical(value) - Radical({1: overlap})).sign() < 0:
        raise CertificateError(f"The largest overlap is {overlap} = {float(overlap):.12g}, more than {value}")


FAMILIES = {
    "minimum-overlap": Family(
        id_pattern=re.compile(r"minimum-overlap"),
        lean_module="LeapsInBounds.Statements.MinimumOverlap",
        lean_statement=minimum_overlap_lean_statement,
        check_witness=minimum_overlap_check_witness,
        witness_bound="upper",
        values="radical",
    ),
}
