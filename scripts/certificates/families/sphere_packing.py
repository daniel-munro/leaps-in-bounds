"""Sphere packing densities in n dimensions."""

import math
import re
from fractions import Fraction
from typing import Any, Mapping

import mpmath
import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..values import parse_radical
from ..witness import read_witness_data


def sphere_packing_lean_statement(params: Mapping[str, int], bound: str, value: int | str) -> tuple[str, list[Any]]:
    name = "RadicalLowerBound" if bound == "lower" else "RadicalUpperBound"
    terms, d = parse_radical(value).lean_args()
    return f"LeapsInBounds.SpherePacking.{name}", [params['n'], terms, d]


def read_rational(text: Any, what: str) -> Fraction:
    try:
        x = Fraction(str(text).strip())
    except (ValueError, ZeroDivisionError):
        raise CertificateError(f"{what} must be rational (an integer, decimal or fraction a/b), not {text!r}")
    return x


def read_periodic(data: str, n: int) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """Parse a periodic packing: n rows of the Gram matrix, then optionally a
    line `translates` and the translation vectors, one per line, in
    coordinates relative to the lattice basis. Entries are separated by
    whitespace."""
    rows = [line.split() for line in data.splitlines() if line.strip() and not line.lstrip().startswith("#")]
    split = next((i for i, r in enumerate(rows) if r == ["translates"]), None)
    gram_rows, translate_rows = (rows, [["0"] * n]) if split is None else (rows[:split], rows[split + 1:])
    if len(gram_rows) != n or any(len(r) != n for r in gram_rows):
        raise CertificateError(f"The Gram matrix must be {n} × {n}")
    if not translate_rows or any(len(r) != n for r in translate_rows):
        raise CertificateError(f"Translation vectors must have {n} coordinates")
    gram = [[read_rational(x, "Gram matrix entries") for x in r] for r in gram_rows]
    translates = [[read_rational(x, "Coordinates") for x in r] for r in translate_rows]
    if any(gram[i][j] != gram[j][i] for i in range(n) for j in range(i)):
        raise CertificateError("The Gram matrix must be symmetric")
    return gram, translates


def quadratic_form_pivots(gram: list[list[Fraction]]) -> list[list[Fraction]]:
    """The matrix q with yᵀ G y = Σᵢ q[i][i] (yᵢ + Σⱼ₍ⱼ₎ᵢ₎ q[i][j] yⱼ)², by
    exact symmetric elimination, checking that G is positive definite."""
    n = len(gram)
    q = [row[:] for row in gram]
    for i in range(n):
        if q[i][i] <= 0:
            raise CertificateError("The Gram matrix must be positive definite")
        for j in range(i + 1, n):
            q[j][i] = q[i][j]
            q[i][j] = q[i][j] / q[i][i]
        for k in range(i + 1, n):
            for l in range(k, n):
                q[k][l] -= q[k][i] * q[i][l]
    for i in range(n):
        for j in range(i):
            q[i][j] = Fraction(0)
    return q


def difference_classes(translates: np.ndarray, q: int) -> np.ndarray:
    """The classes mod q of the differences of two of the translates (given as
    integers mod q), one of each pair ±c, without 0. Raises an error if two
    translates are congruent mod q, which would put two centers together."""
    count, n = translates.shape
    classes = set()
    block = max(1, 2_000_000 // max(1, count * n))
    for start in range(0, count, block):
        d = (translates[start:start + block, None, :] - translates[None, :, :]) % q
        same = ~d.any(axis=2)
        same[np.arange(d.shape[0]), np.arange(start, start + d.shape[0])] = False
        if same.any():
            i, j = np.argwhere(same)[0]
            raise CertificateError(f"Translates {start + i + 1} and {j + 1} differ by a lattice vector")
        d = d.reshape(-1, n)
        neg = (-d) % q
        # The lexicographically smaller of c and -c, compared row by row
        diff = d - neg
        first = np.argmax(diff != 0, axis=1)
        take_neg = diff[np.arange(len(d)), first] > 0
        canon = np.where(take_neg[:, None], neg, d)
        canon = canon[canon.any(axis=1)]
        classes.update(map(bytes, np.unique(canon, axis=0).astype(np.int64)))
    return np.array([np.frombuffer(c, dtype=np.int64) for c in sorted(classes)], dtype=np.int64).reshape(-1, n)


def short_vectors(q: list[list[Fraction]], shifts: np.ndarray, bound: float, chunk: int = 200_000) -> tuple[np.ndarray, np.ndarray]:
    """All (s, v) with v integer and Q(shifts[s] + v) <= bound, for the form Q
    given by q (see quadratic_form_pivots), and possibly a few more: a
    Fincke–Pohst enumeration in floating point, with every interval widened by
    a relative 10⁻⁹, far more than the rounding error, so no vector is missed.
    Returns the shift indices and the vectors v."""
    n = len(q)
    qf = np.array([[float(x) for x in row] for row in q])
    diag = np.diag(qf).copy()
    slack = 1e-9
    found_s, found_v = [], []
    # Each stack entry: level i still to choose (n - 1 down to 0), shift
    # indices, the coordinates of v chosen so far, and the partial sums
    stack = [(n - 1, np.arange(len(shifts)), np.zeros((len(shifts), n), dtype=np.int64), np.zeros(len(shifts)))]
    while stack:
        i, s, v, partial = stack.pop()
        y = shifts[s] + v
        t = y[:, i + 1:] @ qf[i, i + 1:] if i + 1 < n else np.zeros(len(s))
        if np.abs(t).max(initial=0) > 1e6:
            raise CertificateError("The Gram matrix is too badly conditioned to enumerate its short vectors")
        budget = np.maximum(bound * (1 + slack) - partial, 0)
        r = np.sqrt(budget / diag[i]) * (1 + slack) + slack
        c = shifts[s, i]
        lo = np.ceil(-t - r - c).astype(np.int64)
        hi = np.floor(-t + r - c).astype(np.int64)
        counts = np.maximum(hi - lo + 1, 0)
        total = int(counts.sum())
        if total == 0:
            continue
        rep = np.repeat(np.arange(len(s)), counts)
        offsets = np.arange(total) - np.repeat(np.cumsum(counts) - counts, counts)
        vi = lo[rep] + offsets
        new_v = v[rep]
        new_v[:, i] = vi
        new_partial = partial[rep] + diag[i] * (c[rep] + vi + t[rep]) ** 2
        keep = new_partial <= bound * (1 + slack) + slack
        new_s, new_v, new_partial = s[rep][keep], new_v[keep], new_partial[keep]
        if i == 0:
            found_s.append(new_s)
            found_v.append(new_v)
            continue
        for start in range(0, len(new_s), chunk):
            stack.append((i - 1, new_s[start:start + chunk], new_v[start:start + chunk], new_partial[start:start + chunk]))
    if not found_s:
        return np.zeros(0, dtype=np.int64), np.zeros((0, n), dtype=np.int64)
    return np.concatenate(found_s), np.concatenate(found_v)


def exact_norms(gram: np.ndarray, y: np.ndarray) -> list[int]:
    """yᵀ G y for integer rows y and an integer matrix G, exactly."""
    if len(y) == 0:
        return []
    biggest = int(np.abs(y).max()) ** 2 * int(np.abs(gram).max()) * gram.shape[0] ** 2
    if biggest < 2**62:
        return (np.einsum("ij,jk,ik->i", y, gram, y)).tolist()
    g = gram.astype(object)
    return [int(row @ g @ row) for row in y.astype(object)]


def ball_volume_factor(n: int) -> tuple[Fraction, int]:
    """(c, k) with the volume of the unit ball in ℝⁿ equal to c π^k."""
    k = n // 2
    if n % 2 == 0:
        return Fraction(1, math.factorial(k)), k
    return Fraction(2**n * math.factorial(k), math.factorial(n)), k


def density_lower_bound(n: int, count: int, min_norm: Fraction, det: Fraction) -> Fraction:
    """A rational number at most the density count · vol(B) · (√m / 2)ⁿ / √det
    of a periodic packing, from mpmath's interval arithmetic."""
    c, k = ball_volume_factor(n)
    rational = count * c
    under_root = (min_norm / 4) ** n / det
    iv = mpmath.iv
    prec, iv.prec = iv.prec, 512
    try:
        x = (iv.mpf(rational.numerator) / rational.denominator * iv.pi ** k
             * iv.sqrt(iv.mpf(under_root.numerator) / under_root.denominator))
        sign, man, exp, _ = x._mpi_[0]
    finally:
        iv.prec = prec
    value = Fraction(man) * Fraction(2) ** exp
    return -value if sign else value


def sphere_packing_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """Δₙ >= a is witnessed by a periodic packing: the union of N translates
    x₁ + Λ, ..., x_N + Λ of a lattice Λ, with every two of its points at
    squared distance at least m (`min_norm`). Balls of radius √m / 2 about
    them have disjoint interiors, and such a packing has density
    N · vol(B(√m / 2)) / covol(Λ), so scaled to unit balls it's a packing with
    that density.

    The lattice is given by the Gram matrix G of a basis, so covol(Λ) = √det G,
    and the translates by their coordinates in that basis, all rational. Two
    points xᵢ + u and xⱼ + w are at squared distance Q(xᵢ - xⱼ + v), where
    Q(y) = yᵀ G y and v = u - w is an integer vector. So it suffices that no
    nonzero integer v has Q(v) < m, and that for each difference c = xᵢ - xⱼ
    of distinct translates, taken mod 1, no integer v has Q(c + v) < m. A
    Fincke–Pohst enumeration in floating point, widened by far more than its
    rounding error, finds every such vector with Q at most about m, and each is
    then checked exactly. The density is bounded below with interval
    arithmetic, and must be at least the value, which must be rational.
    """
    if cert["witness"].get("format") != "periodic":
        raise CertificateError("Sphere packing witnesses must use format: periodic")
    n = params["n"]
    target = parse_radical(value)
    if set(target.terms) - {1}:
        raise CertificateError("The value must be rational")
    a = target.terms.get(1, Fraction(0))
    if "min_norm" not in cert["witness"]:
        raise CertificateError("The witness needs min_norm: the least squared distance between two centers")
    m = read_rational(cert["witness"]["min_norm"], "min_norm")
    if m <= 0:
        raise CertificateError("min_norm must be positive")
    gram, translates = read_periodic(read_witness_data(cert), n)
    if len(translates) > 100_000:
        raise CertificateError("A witness can have at most 100000 translates")
    q = quadratic_form_pivots(gram)
    det = math.prod(q[i][i] for i in range(n))

    # Integers: G = gram_int / gram_den, translates = t_int / t_den
    gram_den = math.lcm(*(x.denominator for row in gram for x in row))
    gram_int = np.array([[int(x * gram_den) for x in row] for row in gram], dtype=object)
    if np.abs(gram_int).max() < 2**31:
        gram_int = gram_int.astype(np.int64)
    t_den = math.lcm(*(x.denominator for row in translates for x in row))
    if t_den > 2**40:
        raise CertificateError("Translation vectors' coordinates must have denominators at most 2^40")
    t_int = np.array([[int(x * t_den) % t_den for x in row] for row in translates], dtype=np.int64)

    # Shifts mod 1: the lattice itself (0) and the differences of translates
    classes = difference_classes(t_int, t_den) if len(translates) > 1 else np.zeros((0, n), dtype=np.int64)
    shifts_int = np.vstack([np.zeros((1, n), dtype=np.int64), classes])
    shifts = shifts_int / t_den
    s, v = short_vectors(q, shifts, float(m))
    y = shifts_int[s] + t_den * v
    nonzero = y.any(axis=1)
    y = y[nonzero]
    norms = exact_norms(gram_int, y)
    # Q(y / t_den) < m  <=>  yᵀ gram_int y < m · gram_den · t_den²
    limit = m * gram_den * t_den**2
    for row, norm in zip(y, norms):
        if norm < limit:
            vector = " ".join(str(Fraction(int(x), t_den)) for x in row)
            raise CertificateError(f"Two centers differ by ({vector}) in the lattice basis, at squared distance {Fraction(norm, gram_den * t_den**2)}, less than {m}")

    density = density_lower_bound(n, len(translates), m, det)
    if a > density:
        raise CertificateError(f"The packing's density is about {float(density):.12g}, less than {float(a):.12g}")


FAMILIES = {
    "sphere-packing": Family(
        id_pattern=re.compile(r"sphere-packing-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.SpherePacking",
        lean_statement=sphere_packing_lean_statement,
        check_witness=sphere_packing_check_witness,
        witness_bound="lower",
        values="radical",
    ),
}
