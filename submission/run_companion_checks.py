"""Run additional certificates and diagnostics outside the seven-paper suite.

Use Python 3.12 with verify/requirements-papers.txt. Each command runs in
its own process. The program does not run the exploratory PyTorch scan.
The results guides specify which calculations enter proofs.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
from importlib.metadata import version
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]

# Explicit list, so adding a new script cannot cause it to run automatically.
CHECKS = (
    "check_su_motion", "check_price_su3", "audit_extended", "check_extended",
    "audit_price_su3", "check_su_motion_fourier", "check_su_motion_plot",
    "check_time_concavity", "check_bridge_covariance", "check_changed_clock",
    "check_character_ratios", "check_heat_hessian", "check_radial_bridges",
    "check_gap_derivatives", "check_winding_limit", "check_theta_string",
    "audit_cutoff", "check_cut_expansion", "check_cyclic_modes", "check_cyclic_order",
    "check_winding_averages", "check_winding_flow", "check_winding_tp",
    "check_beta_limits", "check_beta_schwarz", "check_beta_schwarz_plot",
    "check_finite_zeros", "check_strict_hurwitz", "check_signed_heat_minors",
    "check_zero_contraction", "check_real_minors", "check_moving_zeros",
    "check_central_heat", "audit_su_central_order", "check_su_order",
    "check_su_recovery", "check_su_thresholds", "check_su_bulk", "check_su_saddle",
    "check_su_critical", "check_su_times", "audit_su_linear", "audit_su_peaks",
    "check_gaussian_graphs", "check_gaussian_heat", "check_entropy",
    "check_price_cut_locus", "check_price_cuts", "check_price_groups",
    "check_price_pole", "check_price_products", "check_price_quotients",
    "check_price_roots", "check_rank_one", "check_profiles", "check_orbits",
    "check_antipodal", "check_cold_spots", "audit_cold_spots", "check_reversal",
    "audit_reversal", "check_exceptional", "diagnose_grassmannian",
    "check_su_fixed", "audit_su_fixed", "audit_su_neighbors", "su_neighbors_bounds",
    "audit_su_phase", "audit_su_winding", "check_higher", "audit_higher",
    "compare_edges", "check_bounds -v", "check_certificate -v", "su4_certificate",
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="a new directory for logs")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    sys.path.insert(0, str(ROOT / "verify"))
    from run_paper_checks import run_one

    folder = args.output.resolve()
    folder.mkdir(parents=True)
    for setting in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[setting] = "1"
    records = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(run_one, name, folder) for name in CHECKS]
        for task in as_completed(futures):
            records.append(task.result())
    data = {
        "python": sys.version.split()[0],
        "packages": {p: version(p) for p in ("python-flint", "numpy", "scipy", "sympy", "mpmath")},
        "runs": sorted(records, key=lambda r: r["name"]),
    }
    (folder / "report.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    failed = [row["name"] for row in records if row["exit"]]
    if failed:
        raise SystemExit("Failed checks: " + ", ".join(failed))
    print(f"All {len(records)} companion commands passed.")


if __name__ == "__main__":
    main()
