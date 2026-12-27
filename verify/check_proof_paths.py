"""Confirm the named dependency paths behind the public Lean statements.

Each arrow in ROUTES is an actual reference in a theorem proof expression.
The checks inspect values, not declaration signatures, imports or source text.
They show how the packaged arguments fit together. A dependency by itself
does not establish that a lemma is logically necessary. For full kernel
replay and axiom reports see check_first_foot.py, check_matrix_heat.py and
check_metric_heat.py.
"""

from __future__ import annotations

import subprocess

from check_first_foot import LEAN, run

# Paths are written from consequence to ingredient. Unqualified paths start
# in HeatKernel.FirstFoot. Each branch must lead back to a stated root.
ROUTES = """
FirstFootStatement.existence DualHeat.lower_exists_unique
FirstFootStatement.original_cdf paper_cdf L₁_cdf L₁_spec first_law_exists_unique first_foot
paper_cdf Edge.tail_derivative
FirstFootStatement.conclusion mean_lt_one
FirstFootStatement.conclusion first_mean_of_law
FirstFootStatement.conclusion L₁_spec
KernelStatement.main MatrixHeat.rise spectral_rise matrix_rise radial_examples
radial_examples spatial_negative spatial_strictAntiOn mixed_neg mean_lt_one
mixed_neg mixed_identity Mixed.mixed
mean_lt_one first_mean_of_law first_foot first_segment left_segment indexed_turn
indexed_turn DualHeat.lower_exists_unique
indexed_turn DualHeat.all_turns
indexed_turn ThetaRows.indexed_products Gaussian.Data.indexed_cdf Gaussian.Data.indexed_centered
Gaussian.Data.indexed_centered Wronskians.Data.shifted_law Motion.indexed_bilinear Motion.indexed_contour
Motion.indexed_contour Contour.graph
Motion.indexed_contour Motion.indexed_minor Motion.conditional_at Motion.indexed_signs
Motion.indexed_minor Motion.eta_pos
Motion.indexed_minor Motion.MinorIdentity.recover
Motion.indexed_minor Motion.local_mean Motion.exact_split Motion.weighted_cost
Motion.local_mean Motion.splitCost_nonneg
Motion.weighted_cost Motion.local_sum Motion.extended_weighted dot_nonneg BlockSigns.total
Motion.extended_weighted Motion.layer_result Motion.layer_pair Layers.loss_cost Layers.loss_drop Pressure.allocate
Motion.layer_result Motion.layer_scalar Motion.scalar BlockCost.Budget.total
radial_examples Radial.witnesses Radial.radial_derivative Radial.displaced_rate
Radial.witnesses SlopeLimit.rising
matrix_rise Lattice.rising_interval Lattice.universal_agrees
matrix_rise Turns.rise Turns.minimizing Turns.HasLength.between Turns.HasLength.lower
spectral_rise Weyl.density_eq Weyl.heat_eq Weyl.poisson Weyl.scale_identity
Weyl.poisson Weyl.trace_identity
MatrixHeat.rise MatrixHeat.arc_distance MatrixHeat.distance_segment MatrixHeat.least_segment
KernelStatement.main MatrixHeat.heat_from MatrixHeat.equation MatrixHeat.classical MatrixHeat.field_flow
MatrixHeat.field_flow MatrixHeat.field_heat MatrixHeat.block_heat MatrixHeat.chi_eigen
MatrixHeat.heat_from MatrixHeat.haar_source MatrixHeat.haar_mass MatrixHeat.weyl_real MatrixHeat.weyl
MatrixHeat.haar_source MatrixHeat.density_nonneg MatrixHeat.rho_nonneg
MatrixHeat.haar_source MatrixHeat.concentrate
KernelStatement.main MatrixHeat.From.unique MatrixHeat.Fundamental.unique MatrixHeat.Fundamental.reflection
MatrixHeat.Fundamental.reflection MatrixHeat.Fundamental.reproduce MatrixHeat.Fundamental.dual_limit
MatrixHeat.Fundamental.dual_limit MatrixHeat.varying MatrixHeat.moving
MatrixHeat.Fundamental.reproduce MatrixHeat.dual_eq MatrixHeat.dual_deriv MatrixHeat.balance MatrixHeat.regular_green
MatrixHeat.main MatrixHeat.rise
MatrixHeat.main MatrixHeat.heat_pos MatrixHeat.density_pos MatrixHeat.analytic_path
MatrixHeat.main MatrixHeat.heat_convolution MatrixHeat.semigroup
MetricStatement.main MetricHeat.rise MatrixHeat.rise
MetricStatement.main MetricHeat.coordinates_exist MetricHeat.Axes.dimension MetricHeat.canonical_total
MetricHeat.Axes.dimension MetricHeat.frame_totals
MetricHeat.coordinates_exist MetricHeat.axes_exist MetricHeat.real_basis
MetricStatement.main MetricHeat.intrinsic_heat MatrixHeat.heat_from
MetricHeat.intrinsic_heat MetricHeat.in_coordinates MetricHeat.Axes.regular_iff MetricHeat.glue_extension
MetricHeat.Axes.regular_iff MetricHeat.Axes.Regular.local_extension MetricHeat.Axes.write_coord
MetricHeat.in_coordinates MetricHeat.Axes.all_frames MetricHeat.Axes.beltrami_eq MetricHeat.Axes.contract
MetricHeat.Axes.beltrami_eq MetricHeat.slope_complex
MetricHeat.Axes.contract MetricHeat.Axes.component MetricHeat.Axes.flux_derivative MetricHeat.densityInv_deriv
MetricHeat.Axes.flux_derivative MetricHeat.Axes.metric_even MetricHeat.Axes.column_adjoint
MetricHeat.densityInv_deriv MetricHeat.deriv_even
MetricHeat.Axes.component MetricHeat.slope_along
MetricStatement.main MetricHeat.Kernel.unique MatrixHeat.From.unique
MetricHeat.Kernel.unique MetricHeat.Kernel.in_frame MetricHeat.Axes.all_frames
MetricStatement.geometry MetricHeat.Axes.lie MetricHeat.Axes.manifold MetricHeat.Axes.transition
MetricStatement.geometry MetricHeat.Axes.compatible MetricHeat.Axes.isRiemannian
MetricStatement.geometry MetricHeat.Axes.left MetricHeat.Axes.restrict MetricHeat.Axes.natural
MetricStatement.geometry MetricHeat.Axes.right MetricHeat.dot_right
MetricStatement.coefficients MetricHeat.Axes.metric_eq MetricHeat.Axes.chain
MetricStatement.coefficients MetricHeat.Axes.metric_posDef MetricHeat.Axes.positive MetricHeat.Axes.nonneg
MetricStatement.equation MetricHeat.Axes.regular_atlas MetricHeat.Axes.contMDiff_iff
MetricStatement.any_solution MetricHeat.failure MetricHeat.Rising.failure
MetricHeat.failure MetricHeat.Kernel.unique
MetricHeat.rise MetricHeat.Axes.isometry MetricHeat.Axes.distance MetricHeat.Axes.standardDistance
MetricHeat.Axes.standardDistance MetricHeat.Axes.arcEDist MetricHeat.Axes.distance_le
MetricHeat.Axes.distance_le MetricHeat.Axes.path_eq MetricHeat.Axes.enorm_deriv MetricHeat.Axes.chain
MetricHeat.Axes.distance_le MetricHeat.closedLength Turns.integral_length
MetricHeat.Axes.arcEDist MatrixHeat.arc_distance
MetricHeat.Axes.arcEDist MetricHeat.Axes.arcLength MetricHeat.Axes.speedArc MetricHeat.arc_unit
MetricHeat.Axes.speedArc MetricHeat.Axes.enorm_deriv
MetricHeat.Axes.speedArc MetricHeat.Axes.smoothArc MetricHeat.Axes.from_ambient
"""
ROOTS = {
    "KernelStatement.main",
    "MetricStatement.main",
    "MetricStatement.geometry",
    "MetricStatement.equation",
    "MetricStatement.coefficients",
    "MetricStatement.any_solution",
    "FirstFootStatement.existence",
    "FirstFootStatement.original_cdf",
    "FirstFootStatement.conclusion",
    "MatrixHeat.main",
}


def name(x: str) -> str:
    if x.startswith(("FirstFootStatement.", "KernelStatement.", "MetricStatement.")):
        return x
    return "HeatKernel.FirstFoot." + x


def paths() -> list[tuple[str, str]]:
    edges = []
    seen = set(ROOTS)
    for row in ROUTES.strip().splitlines():
        parts = row.split()
        if len(parts) < 2 or parts[0] not in seen:
            raise ValueError(f"unconnected path {row}")
        edges.extend(zip(parts, parts[1:]))
        seen.update(parts)
    if len(edges) != len(set(edges)):
        raise ValueError("repeated arrows")
    return edges


def inspect_reader(reader: str, arrows: list[tuple[str, str]]) -> None:
    # Keep the entire reader verbatim. The extra command runs after its
    # theorems and never becomes part of a library or changes its proofs.
    text = (LEAN / (reader + ".lean")).read_text(encoding="utf-8")
    pairs = ",\n      ".join(f"(`{name(src)}, `{name(dst)})" for src, dst in arrows)
    marker = f"Verified {len(arrows)} direct theorem references"
    code = (
        """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let arrows : List (Name × Name) :=
    ["""
        + pairs
        + """]
  for (src, dst) in arrows do
    let some (.thmInfo proof) := env.checked.get.find? src
      | throwError "no source theorem {src}"
    let some (.thmInfo _) := env.checked.get.find? dst
      | throwError "no target theorem {dst}"
    unless proof.value.getUsedConstants.contains dst do
      throwError "{src} does not use {dst} directly"
  IO.println s!"Verified {arrows.length} direct theorem references"
"""
    )
    outcome = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=LEAN,
        input=text + "\n" + code,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    if (
        outcome.returncode
        or marker not in outcome.stdout.splitlines()
        or "warning:" in outcome.stdout
    ):
        raise SystemExit(outcome.stdout)
    print(f"{reader} and dependencies. {marker}.")


def main() -> None:
    print(run("lake", "build", "MetricHeat").strip().splitlines()[-1])
    edges = paths()
    groups = {"FirstFootStatement": [], "KernelStatement": [], "MetricStatement": []}
    for a, b in edges:
        reader = ("FirstFootStatement" if a.startswith("FirstFootStatement.") else
                  "MetricStatement" if a.startswith(("MetricStatement.", "MetricHeat.")) else
                  "KernelStatement")
        groups[reader].append((a, b))
    for reader, arrows in groups.items():
        inspect_reader(reader, arrows)
    print(f"All {len(edges)} direct proof references checked.")


if __name__ == "__main__":
    main()
