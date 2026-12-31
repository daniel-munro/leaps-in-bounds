"""The order in which pull requests' certificates were pushed.

Credit for a bound goes to whoever pushed a certificate for it first, so when
several open pull requests have certificates for the same bound, they're
merged in the order those were pushed. Pull requests that don't compete can be
merged in any order. The same time dates the certificate once it's merged (see
submissions.py).

When a commit was pushed is known from when GitHub created the site's build for
it, which happens within seconds, even if the build has to wait for approval to
run. There's none if the pull request conflicts with main, and then it's when
verify-pr.yml first saw the commit and gave it the `contribution/received`
status. The dates in the commit itself are up to the contributor, so they don't
count.
"""

import datetime
import functools
from dataclasses import dataclass, field
from typing import Any, Iterable

import yaml

from certificates.manifest import HASHED_FIELDS

from .github import api, git, statuses

RECEIVED = "contribution/received"

# A bound: a constant, and lower or upper
Bound = tuple[str, str]


def parse_time(text: str) -> datetime.datetime:
    return datetime.datetime.fromisoformat(text.replace("Z", "+00:00"))


@dataclass
class PullRequest:
    number: int
    author: str
    head: str
    title: str
    created: datetime.datetime
    labels: list[str] = field(default_factory=list)
    # When each bound it has a certificate for was pushed in its current form
    pushed: dict[Bound, datetime.datetime] = field(default_factory=dict)


@functools.cache
def received_at(sha: str) -> datetime.datetime | None:
    # A run keeps its creation time when it's run again
    builds = api(f"actions/runs?head_sha={sha}&event=pull_request&per_page=100")["workflow_runs"]
    noted = [s for s in statuses(sha) if s["context"] == RECEIVED]
    return min((parse_time(item["created_at"]) for item in builds + noted), default=None)


def blobs(commit: str, paths: Iterable[str]) -> list[str]:
    """The contents of some files at a commit, as their hashes."""
    lines = git("ls-tree", "-r", commit, "--", *paths).splitlines()
    return sorted(line.split(None, 2)[2] for line in lines)


def certificates_at(commit: str, main: str) -> dict[str, dict[str, Any]]:
    """The certificates that a commit adds or changes since it branched from
    main, by path. Ones that can't be read are left out."""
    base = git("merge-base", main, commit).strip()
    paths = git("diff", "--name-only", "--no-renames", "--diff-filter=AM", base, commit, "--", "certificates").split("\n")
    result = {}
    for path in paths:
        if path.count("/") != 2 or not path.endswith(".yml"):
            continue
        try:
            cert = yaml.safe_load(git("show", f"{commit}:{path}"))
            if cert["bound"] in ("lower", "upper") and isinstance(cert["constant"], str) and isinstance(cert["kind"], str):
                result[path] = {**cert, "path": path}
        except (yaml.YAMLError, KeyError, TypeError):
            continue
    return result


def files_of(cert: dict[str, Any]) -> list[str]:
    evidence = cert.get(cert["kind"])
    files = [cert["path"]]
    if isinstance(evidence, dict):
        if isinstance(evidence.get("file"), str) and "/" not in evidence["file"]:
            files.append(f"{cert['path'].rsplit('/', 1)[0]}/{evidence['file']}")
        if isinstance(evidence.get("module"), str):
            files.append(f"formal/{evidence['module'].replace('.', '/')}.lean")
    return files


def certificate_at(commit: str, path: str) -> dict[str, Any] | None:
    """A certificate at a commit, or None if it isn't there or can't be read."""
    try:
        cert = yaml.load(git("show", f"{commit}:{path}", check=False), Loader=yaml.CSafeLoader)
    except yaml.YAMLError:
        return None
    if not isinstance(cert, dict) or not {"bound", "value", "kind", "submitted_by"} <= set(cert):
        return None
    return {**cert, "path": path}


def evidence_at(commit: str, path: str) -> tuple[dict[str, Any], list[str]] | None:
    """What a certificate claims at a commit, and its evidence, for telling
    whether it's the same certificate. Its notes, credit and attestation can
    be edited, often by the maintainer, without making it another one."""
    cert = certificate_at(commit, path)
    if cert is None:
        return None
    files = files_of(cert)[1:]
    return {field: cert[field] for field in HASHED_FIELDS if field in cert}, blobs(commit, files) if files else []


def bounds_of(commit: str, main: str) -> dict[Bound, list[str]]:
    """The bounds that a commit has certificates for, with their paths."""
    result: dict[Bound, list[str]] = {}
    for cert in certificates_at(commit, main).values():
        result.setdefault((cert["constant"], cert["bound"]), []).append(cert["path"])
    return result


def receive_times(pr: PullRequest, main: str) -> dict[str, datetime.datetime]:
    """When each of a pull request's commits was received, for those that
    were the latest at some time, which are the ones there's a record of."""
    commits = git("rev-list", "--first-parent", f"{main}..{pr.head}").split()
    return {c: t for c in commits[:60] if (t := received_at(c)) is not None}


def push_time(pr: PullRequest, path: str, received: dict[str, datetime.datetime]) -> datetime.datetime:
    """When a certificate was pushed in its current form: the first time a
    commit of the pull request with the same claim and evidence was received.
    So pushing something else later, editing its notes or merging main doesn't
    change it, but replacing the certificate or force-pushing does."""
    # Not received by the workflow, as when it was opened before there was one
    latest = received.get(pr.head) or max(pr.created, parse_time(git("log", "-1", "--format=%cI", pr.head).strip()))
    current = evidence_at(pr.head, path)
    if current is None:
        return latest
    return min([latest, *(t for c, t in received.items() if evidence_at(c, path) == current)])


def find_push_times(pr: PullRequest, bounds: dict[Bound, list[str]], main: str) -> None:
    """Work out when each bound's certificate was pushed in its current form."""
    if not bounds:
        return
    received = receive_times(pr, main)
    for bound, paths in bounds.items():
        pr.pushed[bound] = max(push_time(pr, path, received) for path in paths)


def waits_for(pr: PullRequest, others: Iterable[PullRequest]) -> list[int]:
    """The other pull requests that have to be handled before this one: those
    by someone else with a certificate for the same bound, pushed earlier.
    (Of one contributor's certificates for a bound, only the best counts.)"""
    return sorted(
        other.number for other in others
        if other.number != pr.number and other.author.lower() != pr.author.lower()
        and any(bound in other.pushed and (other.pushed[bound], other.number) < (time, pr.number)
                for bound, time in pr.pushed.items())
    )
