"""When each certificate was submitted.

The site dates a bound's discovery by when its certificate was pushed, and puts
those pushed on the same day in order. That time comes from GitHub, not the
contributor, so it's kept apart from the certificates, in
certificates/submitted.yml. The pipeline adds to it after certificates are
merged (see scripts/pipeline/submissions.py), so no pull request that adds a
certificate has to change it.
"""

import datetime
import pathlib
from typing import Any, Mapping

import yaml

from .errors import CertificateError


SUBMITTED_FILE = "submitted.yml"
SUBMITTED_PATH = pathlib.Path("certificates") / SUBMITTED_FILE
SUBMITTED_HEADER = """\
# When each certificate was submitted: the time, in UTC, that it was pushed in
# the form that was merged, keyed by certificate ID. Written after certificates
# are merged by scripts/pipeline/submissions.py; see certificates/README.md.
"""


def format_time(time: datetime.datetime) -> str:
    return time.astimezone(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def load_submitted(path: str | pathlib.Path = SUBMITTED_PATH) -> dict[str, str]:
    """Load when each certificate was submitted, as text like
    2026-12-31T09:41:12Z, which sorts in order of time."""
    path = pathlib.Path(path)
    if not path.exists():
        return {}
    with open(path) as file:
        submitted = yaml.load(file, Loader=yaml.CSafeLoader) or {}
    return {cert_id: read_time(time, f"{path}: {cert_id}") for cert_id, time in submitted.items()}


def read_time(time: Any, where: str) -> str:
    if isinstance(time, str):
        try:
            time = datetime.datetime.fromisoformat(time.replace("Z", "+00:00"))
        except ValueError:
            pass
    # YAML reads one without quotes, as when added by hand, as a time already
    if not isinstance(time, datetime.datetime) or time.tzinfo is None:
        raise CertificateError(f"{where}: must be a time in UTC, like 2026-12-31T09:41:12Z")
    return format_time(time)


def write_submitted(submitted: Mapping[str, str], path: str | pathlib.Path = SUBMITTED_PATH) -> None:
    with open(path, "w") as file:
        file.write(SUBMITTED_HEADER)
        yaml.dump({k: submitted[k] for k in sorted(submitted)}, file, sort_keys=False)
