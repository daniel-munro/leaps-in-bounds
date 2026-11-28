"""Moser's worm problem."""

import re
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..values import parse_radical


def moser_worm_lean_statement(params: Mapping[str, int], bound: str, value: int | str) -> tuple[str, list[Any]]:
    name = "RadicalLowerBound" if bound == "lower" else "RadicalUpperBound"
    terms, d = parse_radical(value).lean_args()
    return f"LeapsInBounds.MoserWorm.{name}", [terms, d]


def moser_worm_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    raise CertificateError("Bounds on the worm constant can only be certified by Lean proofs")


FAMILIES = {
    "moser-worm": Family(
        id_pattern=re.compile(r"moser-worm"),
        lean_module="LeapsInBounds.Statements.MoserWorm",
        lean_statement=moser_worm_lean_statement,
        check_witness=moser_worm_check_witness,
        witness_bound=None,
        values="radical",
    ),
}
