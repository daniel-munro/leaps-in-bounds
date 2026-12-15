"""Van der Waerden numbers W(r, k)."""

import re
from typing import Any, Iterable, Iterator, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..witness import BASE36, read_coloring, read_coloring_chunks


def van_der_waerden_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.VanDerWaerden.{name}", [params['r'], params['k'], value]


def has_monochromatic_ap(colors: str, k: int) -> bool:
    """Check whether a coloring (one character per integer) has a
    monochromatic arithmetic progression of length k."""
    n = len(colors)
    for color in set(colors):
        mask = sum(1 << i for i, c in enumerate(colors) if c == color)
        for d in range(1, (n - 1) // (k - 1) + 1):
            ap_starts = mask
            for i in range(1, k):
                ap_starts &= mask >> (i * d)
            if ap_starts:
                return True
    return False


def has_cyclic_ap(members: np.ndarray, k: int) -> bool:
    """Whether a subset of Z_q, given as a boolean array of length q, contains
    a k-term progression a, a + d, ..., a + (k - 1) d mod q with d not 0 mod q
    (its terms may repeat). Progressions with difference -d are those with
    difference d reversed, so d up to q / 2 suffices."""
    q = len(members)
    doubled = np.concatenate([members, members])
    for d in range(1, q // 2 + 1):
        starts = members.copy()
        for i in range(1, k):
            shift = i * d % q
            starts &= doubled[shift:shift + q]
            if not starts.any():
                break
        else:
            return True
    return False


# Largest modulus for checking by modulus, which takes memory in proportion to
# it, and most distinct column prefixes (see read_columns)
MAX_MODULUS = 10_000_000
MAX_COLUMN_PREFIXES = 100_000_000


def rows(chunks: Iterable[np.ndarray], q: int) -> Iterator[np.ndarray]:
    """The values in chunks, in rows of q, and then the rest if any."""
    pieces: list[np.ndarray] = []
    size = 0
    for chunk in chunks:
        pieces.append(chunk)
        size += len(chunk)
        if size < q:
            continue
        data = np.concatenate(pieces)
        full = size - size % q
        for start in range(0, full, q):
            yield data[start:start + q]
        pieces, size = [data[full:]], size - full
    if size:
        yield np.concatenate(pieces)


class Columns:
    """A coloring's columns mod q, read as a stream by read_columns: the
    colors used in each column, and each column up to renaming its colors."""

    def __init__(self, length: int, used: np.ndarray, parents: np.ndarray, labels: np.ndarray,
                 nodes: np.ndarray, rows: int, last: int):
        self.length = length  # integers in the coloring
        self.used = used  # used[c, u]: whether column u uses color c
        self.parents = parents  # the prefix tree of columns (see read_columns)
        self.labels = labels
        self.nodes = nodes  # each column's node in the tree
        self.rows = rows  # complete rows of q
        self.last = last  # integers in the last, incomplete row

    def form(self, node: int) -> bytes:
        """The colors of a node's column prefix, relabeled in order of first
        appearance."""
        out = bytearray()
        while node:
            out.append(self.labels[node])
            node = self.parents[node]
        return bytes(reversed(out))

    def forms_to_check(self, k: int) -> list[bytes]:
        """The columns of at least k integers, up to renaming colors, but not
        one that is, up to renaming, the start of a longer one. Columns differ
        in length by at most one, and the start of a longest column is the
        parent of its node."""
        if self.last:
            longest, shorter = self.nodes[:self.last], self.nodes[self.last:]
            longest_length = self.rows + 1
        else:
            longest, shorter = self.nodes, self.nodes[:0]
            longest_length = self.rows
        check = set()
        if longest_length >= k:
            check |= set(np.unique(longest).tolist())
        if self.rows >= k and len(shorter):
            starts = set(np.unique(self.parents[np.unique(longest)]).tolist())
            check |= set(np.unique(shorter).tolist()) - starts
        return [self.form(node) for node in sorted(check)]


def read_columns(chunks: Iterable[np.ndarray], q: int, colors: int, length: int) -> Columns:
    """Read a coloring of at most length integers, as a stream of arrays of
    colors 0 to colors - 1, by its columns mod q (see
    has_monochromatic_ap_by_modulus), in rows of q integers.

    The columns are kept up to renaming colors, exactly, as a tree of their
    prefixes: node 0 is the empty column, and the others are a parent node and
    the next color, relabeled in order of first appearance in its column. Two
    columns are the same up to renaming exactly when they're at the same node,
    which takes memory for the distinct prefixes, not for the coloring."""
    if not 2 <= q <= MAX_MODULUS:
        raise CertificateError(f"modulus must be from 2 to {MAX_MODULUS}")
    used = np.zeros((colors, q), dtype=bool)
    relabel = np.full((q, colors), -1, dtype=np.int16)  # each column's colors, relabeled
    seen = np.zeros(q, dtype=np.int16)  # colors seen in each column
    nodes = np.zeros(q, dtype=np.int64)
    parents, labels = [np.zeros(1, dtype=np.int64)], [np.zeros(1, dtype=np.uint8)]
    level_start, level_size, total = 0, 1, 1  # the nodes at the columns' current depth
    count = full_rows = last = 0
    columns = np.arange(q)
    for row in rows(chunks, q):
        m = len(row)
        count += m
        if count > length:
            raise CertificateError(f"Coloring has more than {length} integers")
        index = columns[:m]
        used[row, index] = True
        label = relabel[index, row]
        new = label < 0
        if new.any():
            new_index = index[new]
            label[new] = relabel[new_index, row[new]] = seen[new_index]
            seen[new_index] += 1
        # Every column is at the current depth, so its node is one of the
        # level_size nodes from level_start, and its next node is given by
        # that and its next label
        key = (nodes[:m] - level_start) * colors + label
        size = level_size * colors
        if size <= 4 * m + 1024:
            present = np.zeros(size, dtype=bool)
            present[key] = True
            keys = np.flatnonzero(present)
            position = np.zeros(size, dtype=np.int64)
            position[keys] = np.arange(len(keys))
            inverse = position[key]
        else:
            keys, inverse = np.unique(key, return_inverse=True)
        parents.append(level_start + keys // colors)
        labels.append((keys % colors).astype(np.uint8))
        nodes[:m] = total + inverse
        level_start, level_size = total, len(keys)
        total += len(keys)
        if total > MAX_COLUMN_PREFIXES:
            raise CertificateError(
                f"The columns mod {q} have more than {MAX_COLUMN_PREFIXES} distinct prefixes up to renaming colors, "
                "too many to check by modulus")
        if m == q:
            full_rows += 1
        else:
            last = m
    return Columns(count, used, np.concatenate(parents), np.concatenate(labels), nodes, full_rows, last)


def has_monochromatic_ap_by_modulus(columns: Columns, k: int, q: int) -> bool:
    """Check a coloring of 0, ..., N - 1 for a monochromatic k-term progression
    by its structure modulo q, much faster than checking every progression
    when the coloring is built from a block of length q and a shorter base
    sequence, as in product constructions. Column u is the sequence of colors
    of u, u + q, u + 2q, ..., and A_c is the set of residues u mod q whose
    column uses color c. There is no monochromatic progression x_0 + i D
    (i < k, D >= 1) if:

    1. for each color c, A_c contains no k-term progression in Z_q with
       nonzero difference: if q doesn't divide D, the residues of a
       progression of color c would be one, lying in A_c; and
    2. no column has a monochromatic k-term progression: if q divides D,
       the progression lies in one column. Columns shorter than k need no
       check. Others are reduced to their canonical forms, and a form that is
       a prefix of another (column lengths differ by at most one) needs no
       check of its own. The rest are checked progression by progression.

    The coloring is read as a stream by read_columns, so it can be any size.
    Returns True only if a monochromatic progression exists. Raises
    CertificateError if the coloring doesn't have this structure, so that the
    check can't be done this way."""
    if q > columns.length:
        raise CertificateError(f"modulus must be from 2 to the length of the coloring, {columns.length}")

    # 1. The colors used in each column
    for color, used in enumerate(columns.used):
        if not used.any():
            continue
        if used.all():
            raise CertificateError(
                f"Color {BASE36[color]} appears in every residue class mod {q}, so the coloring "
                f"doesn't have the structure for checking by modulus")
        if has_cyclic_ap(used, k):
            raise CertificateError(
                f"The residues mod {q} where color {BASE36[color]} appears contain a {k}-term "
                f"progression, so the coloring can't be checked by modulus {q}")

    # 2. Columns, up to renaming colors
    return any(has_monochromatic_ap(form.decode("latin-1"), k) for form in columns.forms_to_check(k))


def van_der_waerden_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """W(r,k) >= value is witnessed by an r-coloring of value - 1 consecutive
    integers with no monochromatic arithmetic progression of length k. With
    `modulus: q`, the coloring is checked by its structure mod q (see
    has_monochromatic_ap_by_modulus), reading it as a stream, so that a
    generator can print a coloring of any size."""
    r, k = params["r"], params["k"]
    if k < 2:
        raise CertificateError("Van der Waerden witnesses need k >= 2")
    modulus = cert["witness"].get("modulus")
    if modulus is not None:
        if not isinstance(modulus, int) or isinstance(modulus, bool):
            raise CertificateError("modulus must be an integer")
        columns = read_columns(read_coloring_chunks(cert, r), modulus, r, value - 1)
        if columns.length != value - 1:
            raise CertificateError(f"Coloring has {columns.length} integers, but W(r,k) >= {value} needs {value - 1}")
        found = has_monochromatic_ap_by_modulus(columns, k, modulus)
    else:
        colors = read_coloring(cert, r)
        if len(colors) != value - 1:
            raise CertificateError(f"Coloring has {len(colors)} integers, but W(r,k) >= {value} needs {value - 1}")
        found = has_monochromatic_ap(colors, k)
    if found:
        raise CertificateError(f"Coloring has a monochromatic arithmetic progression of length {k}")


FAMILIES = {
    "van-der-waerden": Family(
        id_pattern=re.compile(r"van-der-waerden-(?P<r>\d+)-(?P<k>\d+)"),
        lean_module="LeapsInBounds.Statements.VanDerWaerden",
        lean_statement=van_der_waerden_lean_statement,
        check_witness=van_der_waerden_check_witness,
        witness_bound="lower",
    ),
}
