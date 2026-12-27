"""Run the numerical and algebraic checks of the geodesic monotonicity papers.

Install verify/requirements-papers.txt. Use --full for the complete suite,
including the two long SU sweeps. The output is a fresh folder of separate
logs, plus the interpreter version, script hashes and exit codes. See
SUBMISSION.md for the distinct Lean and PDF checks.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from importlib.metadata import version
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]

SU_SWEEPS = ("check_su_center", "check_su_edge")
CHECKS = {
    "su-projections": (
        "check_zero_gaps",
        "audit_su_projections",
        "check_su_feet_bounds",
        "check_su_feet_characters",
        "check_reflected_kernels",
        "check_radial_values",
        "check_su4_interval",
        "check_su4_pieri",
        "audit_su4_interval",
        "check_heat_normalization",
        "check_projection_mean",
        "check_phase_margin",
        "audit_su_mean",
        "audit_su_feet",
    ),
    "su-n-heat-kernel": (
        "check_su3",
        "check_low_angles",
        "audit_su_analytic",
        "audit_su_middle",
        "audit_su_low",
        "audit_su_low_exact",
        "check_su_uniform",
        "audit_su_uniform",
        "audit_su_uniform --turns",
        "audit_su_uniform --moments",
        "audit_su_center",
        "audit_su_edge",
        "audit_su_edge --profile",
    ),
    "classification": ("check_classification", "audit_classification", "check_global"),
    "isolated": (
        "check_isolated",
        "audit_isolated",
        "check_isolated_times",
        "audit_isolated_times",
        "check_radii",
        "audit_radii",
        "check_sphere_codes",
        "audit_sphere_codes",
        "audit_sphere_fourier",
        "audit_sphere_geometry",
        "diagnose_isolated",
    ),
    "flat-surfaces": (
        "audit_flat_surfaces",
        "check_flat_surfaces",
        "check_flat_reflections",
        "audit_flat_edges",
        "check_flat_roots",
        "audit_flat_roots",
        "check_flat_parity",
        "check_flat_duals",
        "audit_flat_duals",
        "check_flat_intermediate",
        "audit_flat_intermediate",
        "audit_flat_exchange",
        "check_flat_coordinates",
        "audit_flat_coordinates",
        "audit_flat_codes",
    ),
    "short-rises": (
        "check_short_rises",
        "audit_short_rises",
        "check_edge_persistence",
        "check_ray_schedule",
        "check_chord_schedule",
        "check_su4_onset",
        "audit_su4_onset",
        "check_su4_chord",
        "audit_su4_chord",
        "check_su4_ray",
        "audit_su4_ray",
        "check_su4_mellin",
        "audit_su4_mellin",
    ),
    "psp3": (
        "check_psp3",
        "audit_psp3",
        "check_c3",
        "audit_c3",
        "audit_c3_signs",
        "check_c3_bounds",
        "check_c3_early",
        "audit_c3_early",
    ),
}


def run_one(name: str, dest: Path, extra=()) -> dict:
    program, *flags = name.split()
    source = Path("verify") / (program + ".py")
    log = dest / (name.replace(" ", "_") + ".log")
    env = dict(os.environ, PYTHONUTF8="1", PYTHONOPTIMIZE="0", PYTHONDONTWRITEBYTECODE="1")
    start = monotonic()
    print(f"Starting {name}", flush=True)
    with log.open("wb") as stream:
        result = subprocess.run(
            [sys.executable, "-u", str(source), *flags, *extra],
            env=env,
            cwd=ROOT,
            stdout=stream,
            stderr=subprocess.STDOUT,
        )
    elapsed = round(monotonic() - start, 2)
    state = "Passed" if result.returncode == 0 else "FAILED"
    print(f"{state} {name} ({elapsed:g} s)", flush=True)
    return {
        "name": name,
        "seconds": elapsed,
        "exit": result.returncode,
        "program_sha256": sha256((ROOT / source).read_bytes()).hexdigest(),
        "output": log.name,
        "output_sha256": sha256(log.read_bytes()).hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, help="new log directory, defaults to a temporary one"
    )
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument(
        "--full", action="store_true", help="also run both long SU sweeps and compare logs"
    )
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("jobs must be positive")
    if args.output is None:
        dest = Path(tempfile.mkdtemp(prefix="heat-checks-"))
    else:
        dest = args.output.resolve()
        dest.mkdir(parents=True)
    print(f"Output directory {dest}", flush=True)
    records = []
    names = [name for group in CHECKS.values() for name in group]
    if args.full:
        names = [*SU_SWEEPS, *names]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = [pool.submit(run_one, name, dest) for name in names]
        for task in as_completed(tasks):
            records.append(task.result())
    if not any(row["exit"] for row in records):
        flags = ("--logs", str(dest)) if args.full else ()
        records.append(run_one("check_printed_tables", dest, flags))
    data = {
        "python": sys.version.split()[0],
        "full": args.full,
        "packages": {p: version(p) for p in ("python-flint", "numpy", "scipy", "sympy", "mpmath")},
        "runs": sorted(records, key=lambda r: r["name"]),
    }
    (dest / "report.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    failed = [row["name"] for row in records if row["exit"]]
    if failed:
        raise SystemExit("Failed checks: " + ", ".join(failed))
    print(f"All {len(records)} commands passed.")
    if not args.full:
        print("Use --full to include the SU sweeps and compare the printed tables to all logs.")


if __name__ == "__main__":
    main()
