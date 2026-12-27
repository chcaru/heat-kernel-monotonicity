"""Compare complete local runs of one numerical suite. Only the standard library is needed.

From the source tree, pass one or more directories containing report.json.
Use --related for the additional catalogue scripts. Each directory is read
without modification. Programs are verified against this checkout. Recorded
times, interpreter and package versions are not mathematical output.
"""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from run_companion_checks import CHECKS as EXTRA

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))
from run_paper_checks import CHECKS, SU_SWEEPS  # noqa: E402


LEAD = (*SU_SWEEPS, *(s for group in CHECKS.values() for s in group), "check_printed_tables")

# Exact number, position and surrounding text for each printed duration.
# No other numbers, including interval bounds and cell counts, are removed.
_TIMINGS = {
    "check_su_center": (45, r"panels \d+ \[[\d, ()]+\] ", ""),
    "check_su_edge": (44, r"\d+ \[[\d, ()]+\] ", ""),
    "check_bounds -v": (1, r"Ran 5 tests in ", "s"),
    "check_certificate -v": (1, r"Ran 3 tests in ", "s"),
    "check_price_su3": (6, r"panel \d+ \d+ matrices checked in ", " s"),
    "check_su_bulk": (54, r".+ \d+ pairs, seconds ", ""),
    "check_su_motion": (9, r"\d+ positive Bernstein tests \d+ seconds ", ""),
    "check_su_times": (36, r"\d+ (?:0\.375|0\.5|16|32) \d+ edge pairs ", ""),
}


def require(ok, label):
    if not ok:
        raise ValueError(f"Numerical comparison failed for {label}")


def digest(body):
    return sha256(body).hexdigest()


def normalized(name, body):
    text = body.decode("utf-8").replace("\r\n", "\n")
    if name in _TIMINGS:
        count, prefix, suffix = _TIMINGS[name]
        pattern = rf"^({prefix})[0-9]+\.[0-9]+{suffix}$"
        text, n = re.subn(pattern, r"\1<time>" + suffix, text, flags=re.M)
        require(n == count, f"{name}, expected {count} durations and found {n}")
    return text.encode("utf-8")


def read_run(path, names):
    record = json.loads((path / "report.json").read_bytes())
    runs = record["runs"]
    require(names == EXTRA or record.get("full") is True, "need --full for lead suite")
    require(sorted(names) == sorted(row["name"] for row in runs), f"command list in {path}")
    raw, clean = {}, {}
    for row in runs:
        name = row["name"]
        code = ROOT / "verify" / (name.split()[0] + ".py")
        program = code.read_bytes().replace(b"\r\n", b"\n")
        require(row["program_sha256"] in {digest(program), digest(program.replace(b"\n", b"\r\n"))},
                f"program {name}")
        filename = name.replace(" ", "_") + ".log"
        require(row["exit"] == 0 and row["output"] == filename, filename)
        blob = (path / filename).read_bytes()
        require(digest(blob) == row["output_sha256"], f"hash {filename}")
        raw[filename] = digest(blob)
        clean[filename] = digest(normalized(name, blob))
    require(set(raw) == {p.name for p in path.glob("*.log")}, f"logs in {path}")
    return raw, clean


def compare(paths, names, expected=None):
    original, reference = read_run(paths[0], names)
    identical = set(reference)
    for path in paths[1:]:
        raw, clean = read_run(path, names)
        for key in reference:
            require(reference[key] == clean[key], f"{key} in {path}")
            if original[key] != raw[key]:
                identical.discard(key)
    manifest = "".join(f"{reference[key]}  {key}\n" for key in sorted(reference))
    signature = digest(manifest.encode("utf-8"))
    require(expected is None or expected == signature, f"expected digest {expected}, got {signature}")
    print(f"{len(paths)} complete run(s), {len(names)} verified commands each.")
    if len(paths) > 1:
        print(f"{len(identical)} logs are byte-identical across all runs.")
        print("All logs agree after line-ending and elapsed-time normalization.")
    print(f"SHA-256 of the normalized log manifest  {signature}")
    return signature


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--related", action="store_true", help="compare the 75 additional commands")
    parser.add_argument("--expect", help="also require this normalized manifest digest")
    parser.add_argument("folders", nargs="+", type=Path, help="directories containing report.json")
    args = parser.parse_args()
    compare(args.folders, EXTRA if args.related else LEAD, args.expect)
