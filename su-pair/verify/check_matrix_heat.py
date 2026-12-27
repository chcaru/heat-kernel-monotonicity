"""Build and audit the classical heat kernel on SU(n), including the strict rise.

Run python verify/check_matrix_heat.py --fresh from the repository root.
The two project libraries are replayed together. The complementary reader
statements and named audits of the first library are in check_first_foot.py.
"""
from __future__ import annotations

import argparse
import re
import sys

from check_first_foot import LEAN, audit, audit_imports, run

READERS = {
    "measure", "integration", "smooth", "characterization", "existence", "uniqueness",
    "probability", "convolution", "diagonal", "gaussian", "decay", "formulas",
    "any_solution", "main",
}


def declarations() -> set[str]:
    """Cover all explicitly named theorems in the new library.

    The kernel walk also covers generated and private declarations, regardless
    of source syntax. This additional check catches stale named reports.
    """
    names = []
    files = [LEAN / "MatrixHeat.lean", *sorted((LEAN / "MatrixHeat").rglob("*.lean"))]
    for f in files:
        text = f.read_text(encoding="utf-8")
        names.extend(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
    if len(names) != len(set(names)) or not {"main", "rise", "obstruction",
            "heat_from", "From.unique", "heat_convolution", "off_diagonal",
            "diagonal_limit", "weyl", "classical", "chi_eigen"} <= set(names):
        raise SystemExit("Missing, ambiguous or duplicate MatrixHeat theorem names")
    return {"MatrixHeat." + name for name in names}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay MatrixHeat and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "MatrixHeat", "ProofAudit").strip().splitlines()[-1])
    audit_imports("KernelImportAudit.lean", ("FirstFoot", "MatrixHeat"))
    names = declarations()
    if audit("KernelAudit.lean", "HeatKernel.FirstFoot", names) != len(names):
        raise SystemExit("MatrixHeat named report contains extra entries")
    audit("KernelStatement.lean", "KernelStatement", READERS)
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "MatrixHeat").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
