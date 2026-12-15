"""Ramsey multiplicity constants of complete graphs."""

import math
import re
from fractions import Fraction
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..graphs import decode_graph6
from ..values import Radical, parse_radical
from ..witness import read_witness_data


MAX_VERTICES = 4096


def ramsey_multiplicity_lean_statement(params: Mapping[str, int], bound: str, value: int | str) -> tuple[str, list[Any]]:
    name = "RadicalLowerBound" if bound == "lower" else "RadicalUpperBound"
    terms, d = parse_radical(value).lean_args()
    return f"LeapsInBounds.RamseyMultiplicity.{name}", [params["t"], terms, d]


def stirling2(n: int, k: int) -> int:
    """The Stirling number of the second kind S(n, k)."""
    return sum((-1) ** i * math.comb(k, i) * (k - i) ** n for i in range(k + 1)) // math.factorial(k)


def maps_onto_clique(t: int, j: int, looped: int) -> int:
    """The number of maps from the t vertices of K_t onto a j-clique, with
    `looped` of its vertices carrying a loop, that are homomorphisms: maps
    onto the clique in which only looped vertices are hit more than once.
    The j - looped unlooped vertices take distinct vertices of K_t, and the
    rest of K_t maps onto the looped ones."""
    single = j - looped
    if single > t or (looped == 0 and t != j):
        return 0
    return math.perm(t, single) * math.factorial(looped) * stirling2(t - single, looped)


def clique_counts(adj: list[int], loops: int, t: int) -> list[list[int]]:
    """counts[j][l]: the number of j-cliques (j <= t) of the simple graph with
    adjacency bitsets adj, l of whose vertices are in the bitset loops.
    Cliques are listed in increasing order of their vertices, and those of
    the largest size counted by popcount rather than listed."""
    n = len(adj)
    counts = [[0] * (t + 1) for _ in range(t + 1)]
    counts[0][0] = 1
    later = [adj[v] >> (v + 1) << (v + 1) for v in range(n)]

    def extend(size: int, looped: int, candidates: int) -> None:
        # Cliques of size + 1 adding one of the candidates
        in_loops = (candidates & loops).bit_count()
        counts[size + 1][looped + 1] += in_loops
        counts[size + 1][looped] += candidates.bit_count() - in_loops
        if size + 1 == t:
            return
        while candidates:
            low = candidates & -candidates
            v = low.bit_length() - 1
            candidates ^= low
            extend(size + 1, looped + (loops >> v & 1), candidates & later[v])

    if t >= 1:
        extend(0, 0, (1 << n) - 1)
    return counts


def homomorphisms(adj: list[int], loops: int, t: int) -> int:
    """The number of maps from the vertices of K_t to the vertices of the
    graph with adjacency adj and loops at the vertices in loops, taking
    every pair of distinct vertices of K_t to an edge or a loop."""
    counts = clique_counts(adj, loops, t)
    return sum(counts[j][l] * maps_onto_clique(t, j, l) for j in range(1, t + 1) for l in range(j + 1))


def graph6_density(adj: list[int], t: int) -> Fraction:
    """The density of monochromatic K_t in blow-ups of the coloring of K_n
    with the edges of the graph red and its non-edges blue, with the edges
    inside each blown-up vertex blue."""
    n = len(adj)
    full = (1 << n) - 1
    blue = [full & ~a & ~(1 << v) for v, a in enumerate(adj)]
    total = homomorphisms(adj, 0, t) + homomorphisms(blue, full, t)
    return Fraction(total, n ** t)


def read_cayley(data: str) -> tuple[list[int], dict[tuple[int, ...], Fraction]]:
    """Read a weighted Cayley coloring: the orders of the cyclic factors of
    an abelian group on the first line, then one line per group element with
    a positive red density: its coordinates joined by commas, and the density
    (an integer, decimal or fraction a/b in (0, 1]), 1 if omitted."""
    lines = [line.split("#")[0].strip() for line in data.splitlines()]
    lines = [line for line in lines if line]
    if not lines:
        raise CertificateError("Witness is empty")
    try:
        moduli = [int(m) for m in lines[0].split()]
    except ValueError:
        raise CertificateError("The first line must give the orders of the cyclic factors, separated by spaces")
    if not moduli or any(m < 1 for m in moduli) or math.prod(moduli) > MAX_VERTICES:
        raise CertificateError(f"The group must have between 1 and {MAX_VERTICES} elements")
    red = {}
    for line in lines[1:]:
        words = line.split()
        if len(words) not in (1, 2):
            raise CertificateError(f"Can't read the line {line[:60]!r}")
        try:
            g = tuple(int(x) for x in words[0].split(","))
            density = Fraction(words[1]) if len(words) == 2 else Fraction(1)
        except (ValueError, ZeroDivisionError):
            raise CertificateError(f"Can't read the line {line[:60]!r}")
        if len(g) != len(moduli) or any(not 0 <= x < m for x, m in zip(g, moduli)):
            raise CertificateError(f"{words[0]} isn't an element of the group")
        if not 0 < density <= 1:
            raise CertificateError(f"The density of {words[0]} must be in (0, 1]")
        if g in red:
            raise CertificateError(f"{words[0]} is listed twice")
        red[g] = density
    for g, density in red.items():
        if red.get(tuple(-x % m for x, m in zip(g, moduli)), 0) != density:
            raise CertificateError(f"The density of {','.join(map(str, g))} differs from that of its inverse")
    return moduli, red


def cayley_density(moduli: list[int], red: dict[tuple[int, ...], Fraction], t: int) -> Fraction:
    """The density of monochromatic K_t in the step graphon with equal parts
    indexed by the group, in which the red density between the parts x and y
    is that of y - x.

    That density is n^-t times the sum, over all maps from the vertices of
    K_t to the group, of the products of the red densities, or the blue
    densities, of the differences of their images. Fixing the image of the
    first vertex at 0 divides it by n."""
    n = math.prod(moduli)
    elements = list(np.ndindex(*moduli))
    index = {g: i for i, g in enumerate(elements)}
    densities = [red.get(g, Fraction(0)) for g in elements]
    if all(d in (0, 1) for d in densities):
        # Cliques containing 0 in the Cayley graph are 0 and cliques of its
        # neighbors. Counting those, every j-clique is counted j times.
        total = 0
        for color in (1, 0):
            members = [i for i in range(1, n) if densities[i] == color]
            position = {i: k for k, i in enumerate(members)}
            adj = [0] * len(members)
            for k, i in enumerate(members):
                for k2, i2 in enumerate(members):
                    diff = tuple((a - b) % m for a, b, m in zip(elements[i2], elements[i], moduli))
                    if densities[index[diff]] == color:
                        adj[k] |= 1 << k2
            counts = clique_counts(adj, 0, t - 1)
            looped = densities[0] == color
            for j in range(1, t + 1):
                cliques = n * counts[j - 1][0] // j
                total += cliques * maps_onto_clique(t, j, j if looped else 0)
        return Fraction(total, n ** t)
    denominator = math.lcm(*(d.denominator for d in densities))
    total = 0
    for weights in ([int(d * denominator) for d in densities], [denominator - int(d * denominator) for d in densities]):
        weight = np.array(weights, dtype=object)
        # shifted[v][u] = weight(u - v)
        coords = np.array(elements, dtype=np.int64).reshape(n, len(moduli))
        mods = np.array(moduli, dtype=np.int64)
        flat = np.zeros((n, n), dtype=np.int64)
        for v in range(n):
            diffs = (coords - coords[v]) % mods
            flat[v] = np.ravel_multi_index(diffs.T, moduli)
        total += rooted_sum(weight, flat, t)
    return Fraction(n * total, n ** t * denominator ** math.comb(t, 2))


def rooted_sum(weight: np.ndarray, shift: np.ndarray, t: int) -> int:
    """The sum, over maps from the vertices 1, ..., t - 1 of K_t to the group
    (vertex 0 going to 0), of the products of the weights of the differences
    of the images of all pairs."""
    if t == 1:
        return 1

    def extend(depth: int, product: int, column: np.ndarray) -> int:
        # column[u]: the product of the weights between u and the images
        # chosen so far (0 and depth - 1 others)
        if depth == t - 1:
            return product * int(column.sum())
        total = 0
        for v in np.flatnonzero(column):
            total += extend(depth + 1, product * int(column[v]), column * weight[shift[v]])
        return total

    return extend(1, 1, weight.copy())


def ramsey_multiplicity_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """c_t <= value is witnessed by a red/blue coloring whose blow-ups have a
    density of monochromatic K_t at most value: a graph in graph6, whose
    edges are red, or a weighted Cayley coloring of an abelian group, both
    computed exactly."""
    t = params["t"]
    fmt = cert["witness"].get("format")
    data = read_witness_data(cert)
    if fmt == "graph6":
        adj = decode_graph6(data)
        if len(adj) > MAX_VERTICES:
            raise CertificateError(f"The graph has more than {MAX_VERTICES} vertices")
        density = graph6_density(adj, t)
    elif fmt == "cayley":
        density = cayley_density(*read_cayley(data), t)
    else:
        raise CertificateError("Ramsey multiplicity witnesses must use format: graph6 or cayley")
    if (parse_radical(value) - Radical({1: density})).sign() < 0:
        raise CertificateError(f"The density of monochromatic K_{t} is {density} = {float(density):.12g}, more than {value}")


FAMILIES = {
    "ramsey-multiplicity": Family(
        id_pattern=re.compile(r"ramsey-multiplicity-(?P<t>\d+)"),
        lean_module="LeapsInBounds.Statements.RamseyMultiplicity",
        lean_statement=ramsey_multiplicity_lean_statement,
        check_witness=ramsey_multiplicity_check_witness,
        witness_bound="upper",
        values="radical",
    ),
}
