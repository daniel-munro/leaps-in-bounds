"""Zarankiewicz numbers Z(m, n, 3, 3) and Z(n, n, 4, 4)."""

import itertools
import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family


def zarankiewicz_k33_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.Zarankiewicz.{name}", [3, 3, params["m"], params["n"], value]


def zarankiewicz_k44_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.Zarankiewicz.{name}", [4, 4, params["n"], params["n"], value]


def _read_binary_matrix(cert: Mapping[str, Any], m: int, n: int) -> list[int]:
    witness = cert.get("witness", {})
    data = witness.get("data", {}) if isinstance(witness, Mapping) else {}
    rows = data.get("matrix") if isinstance(data, Mapping) else None
    if not isinstance(rows, list) or len(rows) != m:
        raise CertificateError(f"Expected 'matrix' to be a list of {m} binary strings")
    masks: list[int] = []
    for r, row in enumerate(rows):
        if not isinstance(row, str) or len(row) != n or any(ch not in ("0", "1") for ch in row):
            raise CertificateError(f"Row {r} must be a binary string of length {n}")
        mask = 0
        for c, ch in enumerate(row):
            if ch == "1":
                mask |= 1 << c
        masks.append(mask)
    return masks


def _check_k_free(masks: list[int], s: int, t: int) -> None:
    m = len(masks)
    if s == 3:
        for i in range(m):
            ri = masks[i]
            for j in range(i + 1, m):
                rij = ri & masks[j]
                if rij.bit_count() < t:
                    continue
                for k in range(j + 1, m):
                    if (rij & masks[k]).bit_count() >= t:
                        raise CertificateError(f"Matrix contains K_{{3,{t}}} on rows ({i}, {j}, {k})")
    elif s == 4:
        for i in range(m):
            ri = masks[i]
            for j in range(i + 1, m):
                rij = ri & masks[j]
                if rij.bit_count() < t:
                    continue
                for k in range(j + 1, m):
                    rijk = rij & masks[k]
                    if rijk.bit_count() < t:
                        continue
                    for l in range(k + 1, m):
                        if (rijk & masks[l]).bit_count() >= t:
                            raise CertificateError(f"Matrix contains K_{{4,{t}}} on rows ({i}, {j}, {k}, {l})")
    else:
        for combo in itertools.combinations(range(m), s):
            acc = masks[combo[0]]
            for idx in combo[1:]:
                acc &= masks[idx]
                if acc.bit_count() < t:
                    break
            else:
                if acc.bit_count() >= t:
                    raise CertificateError(f"Matrix contains K_{{{s},{t}}} on rows {combo}")


def zarankiewicz_k33_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    m, n = params["m"], params["n"]
    masks = _read_binary_matrix(cert, m, n)
    ones = sum(x.bit_count() for x in masks)
    if ones < value:
        raise CertificateError(f"Matrix has {ones} ones, fewer than claimed lower bound {value}")
    _check_k_free(masks, 3, 3)


def zarankiewicz_k44_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    n = params["n"]
    masks = _read_binary_matrix(cert, n, n)
    ones = sum(x.bit_count() for x in masks)
    if ones < value:
        raise CertificateError(f"Matrix has {ones} ones, fewer than claimed lower bound {value}")
    _check_k_free(masks, 4, 4)


FAMILIES = {
    "zarankiewicz-k33": Family(
        id_pattern=re.compile(r"zarankiewicz-k33-(?P<m>\d+)-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.Zarankiewicz",
        lean_statement=zarankiewicz_k33_lean_statement,
        check_witness=zarankiewicz_k33_check_witness,
        witness_bound="lower",
    ),
    "zarankiewicz-k44": Family(
        id_pattern=re.compile(r"zarankiewicz-k44-(?P<n>\d+)"),
        lean_module="LeapsInBounds.Statements.Zarankiewicz",
        lean_statement=zarankiewicz_k44_lean_statement,
        check_witness=zarankiewicz_k44_check_witness,
        witness_bound="lower",
    ),
}
