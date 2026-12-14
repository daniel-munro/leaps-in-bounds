"""Narrow admissible tuples."""

import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..witness import read_witness_data


def admissible_tuple_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.AdmissibleTuple.{name}", [params['k'], value]


def primes_up_to(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = bytearray([1]) * (n + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(n ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(range(p * p, n + 1, p)))
    return [p for p in range(n + 1) if sieve[p]]


def admissible_tuple_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """H(k) <= value is witnessed by k distinct integers in 0, ..., value that
    miss a residue class modulo every prime. A prime p > k can't have all its
    classes hit by k integers, so only primes p <= k are checked."""
    if cert["witness"].get("format") != "tuple":
        raise CertificateError("Admissible tuple witnesses must use format: tuple")
    try:
        tup = [int(x) for x in read_witness_data(cert).replace(",", " ").split()]
    except ValueError:
        raise CertificateError("Tuple elements must be integers")
    k = params["k"]
    if len(tup) != k:
        raise CertificateError(f"Tuple has {len(tup)} elements, not {k}")
    if len(set(tup)) != k:
        raise CertificateError("Tuple elements must be distinct")
    if any(not 0 <= a <= value for a in tup):
        raise CertificateError(f"Tuple elements must be between 0 and {value}")
    for p in primes_up_to(k):
        if len({a % p for a in tup}) == p:
            raise CertificateError(f"Tuple meets every residue class modulo {p}")


FAMILIES = {
    "admissible-tuple": Family(
        id_pattern=re.compile(r"admissible-tuple-(?P<k>\d+)"),
        lean_module="LeapsInBounds.Statements.AdmissibleTuple",
        lean_statement=admissible_tuple_lean_statement,
        check_witness=admissible_tuple_check_witness,
        witness_bound="upper",
    ),
}
