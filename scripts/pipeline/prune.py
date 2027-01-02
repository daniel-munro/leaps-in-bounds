"""Keep only the best certificate of each search.

A contributor whose search is still going may submit one record after another
for the same bound. Certificates by one contributor for the same side of a
constant count as one search, or run, while each was submitted within a day of
the one before, with nobody else's in between. Only the best of a run is kept.
One by someone else starts a new run, so that it keeps its place in the
history, as does the record it beat.

The pipeline does this whenever it records merged certificates (see act.py).
To do it by hand, from the root of the repository:
    PYTHONPATH=scripts python -m pipeline.prune [--dry-run]
"""

import argparse
import datetime
import itertools
import pathlib
from typing import Any, Iterable, Mapping

from certificates import certificate_status, load_certificates, load_manifest, load_submitted, write_manifest, write_submitted
from certificates.lean import FORMAL_DIR
from certificates.manifest import LEAN_IMPORT, evidence_files
from certificates.values import parse_radical

from .queue import parse_time

# The longest time between consecutive certificates of a run
MAX_GAP = datetime.timedelta(hours=24)
# A certificate gives way only to one whose evidence is at least as good. One
# that hasn't been checked may yet fail, so nothing gives way to it.
STATUS_RANK = {"verified": 2, "attested": 1}


def account(cert: Mapping[str, Any]) -> str:
    """Who submitted a loaded certificate: their username, or else their name."""
    return (cert["submitted_by_github"] or cert["submitted_by"]).lower()


def is_stronger(a: Mapping[str, Any], b: Mapping[str, Any]) -> bool:
    """Whether a's bound is strictly stronger than b's, compared exactly,
    since records can differ by less than a float can tell."""
    difference = (parse_radical(a["value"]) - parse_radical(b["value"])).sign()
    return difference > 0 if a["bound"] == "lower" else difference < 0


def find_runs(
    certificates: Mapping[str, Mapping[str, Any]], submitted: Mapping[str, str],
) -> list[list[Mapping[str, Any]]]:
    """The runs of more than one certificate, each in order of submission.
    Certificates with no time recorded yet are left for when they have one,
    along with any others for the same bound."""
    bounds: dict[tuple[str, str], list[Mapping[str, Any]]] = {}
    for cert in certificates.values():
        bounds.setdefault((cert["constant"], cert["bound"]), []).append(cert)
    runs = []
    for certs in bounds.values():
        if len(certs) < 2 or any(cert["id"] not in submitted for cert in certs):
            continue
        certs.sort(key=lambda cert: (submitted[cert["id"]], cert["id"]))
        run = certs[:1]
        for previous, cert in itertools.pairwise(certs):
            gap = parse_time(submitted[cert["id"]]) - parse_time(submitted[previous["id"]])
            if account(cert) != account(previous) or gap > MAX_GAP:
                runs.append(run)
                run = []
            run.append(cert)
        runs.append(run)
    return [run for run in runs if len(run) > 1]


def find_beaten(
    certificates: Mapping[str, Mapping[str, Any]],
    submitted: Mapping[str, str],
    manifest: Mapping[str, Mapping[str, Any]],
) -> dict[str, str]:
    """The certificates to remove, each with the one that's kept instead."""
    beaten = {}
    for run in find_runs(certificates, submitted):
        rank = {cert["id"]: STATUS_RANK.get(certificate_status(cert, manifest), 0) for cert in run}
        for cert in run:
            better = [other for other in run if rank[other["id"]] >= max(rank[cert["id"]], 1)
                      and is_stronger(other, cert)]
            if better:
                best = better[0]
                for other in better[1:]:
                    if is_stronger(other, best):
                        best = other
                beaten[cert["id"]] = best["id"]
    return beaten


def unused_files(
    certificates: Mapping[str, Mapping[str, Any]], removed: Iterable[str], formal: pathlib.Path = FORMAL_DIR,
) -> list[pathlib.Path]:
    """The evidence files of the removed certificates that nothing else
    needs: neither another certificate nor a Lean file that stays."""
    removed = set(removed)
    unused = {path for cert_id in removed for path in evidence_files(certificates[cert_id])}
    if not unused:
        return []
    for cert_id, cert in certificates.items():
        if cert_id not in removed:
            unused.difference_update(evidence_files(cert))
    if any(path.suffix == ".lean" for path in unused):
        imports = {
            path: {formal / (module.replace(".", "/") + ".lean") for module in LEAN_IMPORT.findall(path.read_text())}
            for path in [*formal.glob("*.lean"), *(formal / "LeapsInBounds").rglob("*.lean")]
        }
        while needed := {p for path, found in imports.items() if path not in unused for p in found} & unused:
            unused -= needed
    return sorted(unused)


def prune(
    certificates: Mapping[str, Mapping[str, Any]],
    submitted: dict[str, str],
    manifest: dict[str, dict[str, Any]],
    dry_run: bool = False,
) -> dict[str, str]:
    """Remove the certificates beaten in their run, with the files that only
    they use and their entries in `submitted` and `manifest`, which the caller
    writes. Returns those removed, each with the one that's kept instead."""
    beaten = find_beaten(certificates, submitted, manifest)
    if dry_run or not beaten:
        return beaten
    for path in unused_files(certificates, beaten):
        path.unlink()
    for cert_id in beaten:
        pathlib.Path(certificates[cert_id]["path"]).unlink()
        submitted.pop(cert_id, None)
        manifest.pop(cert_id, None)
    return beaten


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dry-run", action="store_true", help="only say what would be removed")
    args = parser.parse_args()
    certificates, submitted, manifest = load_certificates(), load_submitted(), load_manifest()
    beaten = prune(certificates, submitted, manifest, args.dry_run)
    if beaten and not args.dry_run:
        write_submitted(submitted)
        write_manifest(manifest)
    for cert_id, kept in sorted(beaten.items()):
        print(f"{cert_id} -> {kept}")
    print(f"{len(beaten)} of {len(certificates)} certificates {'would be ' if args.dry_run else ''}removed")


if __name__ == "__main__":
    main()
