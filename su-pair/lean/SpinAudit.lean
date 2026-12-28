/-
Run with lake env lean SpinAudit.lean. This file remains outside the proof library.
-/
import SpinCover
import ProofAudit

#print axioms HeatKernel.Spin.clifford
#print axioms HeatKernel.Spin.blade_inj
#print axioms HeatKernel.Spin.blade_range
#print axioms HeatKernel.Spin.covering
#print axioms HeatKernel.Spin.sheets
#print axioms HeatKernel.Spin.over_antipode
#print axioms HeatKernel.Spin.central
#print axioms HeatKernel.Spin.vector_action
#print axioms HeatKernel.Spin.vector_exp
#print axioms HeatKernel.Spin.move_deriv
#print axioms HeatKernel.Spin.Change.acts
#print axioms HeatKernel.Spin.switch_sheet
#print axioms HeatKernel.Spin.Frame.commutes
#print axioms HeatKernel.Spin.flow_exists
#print axioms HeatKernel.Spin.Flow.positive
#print axioms HeatKernel.Spin.push
#print axioms HeatKernel.Spin.Frame.green
#print axioms HeatKernel.Spin.Solution.dual
#print axioms HeatKernel.Spin.Flow.gradient_bound
#print axioms HeatKernel.Spin.down_source
#print axioms HeatKernel.Spin.Flow.smooth_at
#print axioms HeatKernel.Spin.Flow.uniform
#print axioms HeatKernel.Spin.Samples.orthogonal
#print axioms HeatKernel.Spin.Samples.bound
#print axioms HeatKernel.Spin.Stable.diff
#print axioms HeatKernel.Spin.Stable.spatial
#print axioms HeatKernel.Spin.Stable.derivative
#print axioms HeatKernel.Spin.Stable.solution
#print axioms HeatKernel.Spin.dense
#print axioms HeatKernel.Spin.Tests.starts
#print axioms HeatKernel.Spin.exists_kernel
#print axioms HeatKernel.Spin.Fundamental.mass
#print axioms HeatKernel.Spin.Fundamental.nonneg
#print axioms HeatKernel.Spin.Fundamental.unique
#print axioms HeatKernel.Spin.Fundamental.intrinsic
#print axioms HeatKernel.Spin.Fundamental.reflected
#print axioms HeatKernel.Spin.Fundamental.fiber
#print axioms HeatKernel.Spin.Fundamental.antipodal
#print axioms HeatKernel.Spin.Fundamental.increasing
#print axioms HeatKernel.Spin.sum_flip
#print axioms HeatKernel.Spin.Fundamental.critical
#print axioms HeatKernel.Spin.Fundamental.equal_mixed
#print axioms HeatKernel.Spin.Fundamental.hessian
#print axioms HeatKernel.Spin.Fundamental.positive_definite
#print axioms HeatKernel.Spin.patch
#print axioms HeatKernel.Spin.Fundamental.strict
#print axioms HeatKernel.Spin.spin_cold

open Lean

/-- Check that particular proofs actually occur upstream of a result.
Follow values rather than statement types. A reference records use,
without implying logical necessity. -/
private def requireProofUses (root : Name) (targets : List Name) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut todo := #[root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "missing {n}"
    match c with
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | _ => pure ()
  for target in targets do
    let some (.thmInfo _) := env.checked.get.find? target | throwError "missing theorem {target}"
    unless seen.contains target do throwError "no proof path from {root} to {target}"
    IO.println s!"verified path {root} to {target}"

set_option maxHeartbeats 0 in
run_cmd do
  auditProject [`FirstFoot, `MatrixHeat, `MetricHeat, `CommonRay, `SmallRanks, `ClassicalGroups, `SpinCover]
  requireProofUses `HeatKernel.Spin.spin_cold
    [`HeatKernel.Spin.blade_range,
     `HeatKernel.Spin.covering,
     `HeatKernel.Spin.over_antipode,
     `HeatKernel.Spin.central,
     `HeatKernel.Spin.exists_kernel,
     `HeatKernel.Spin.flow_exists,
     `HeatKernel.Spin.Flow.positive,
     `HeatKernel.Spin.Solution.dual,
     `HeatKernel.Spin.Flow.smooth_at,
     `HeatKernel.Spin.Flow.gradient_bound,
     `HeatKernel.Spin.Stable.solution,
     `HeatKernel.Spin.Tests.starts,
     `HeatKernel.Spin.Fundamental.unique,
     `HeatKernel.Spin.Fundamental.intrinsic,
     `HeatKernel.Spin.Fundamental.strict,
     `HeatKernel.Spin.Fundamental.hessian,
     `HeatKernel.Spin.Fundamental.positive_definite,
     `HeatKernel.Spin.Fundamental.increasing,
     `HeatKernel.Spin.sum_flip,
     `HeatKernel.Spin.switch_sheet,
     `HeatKernel.Spin.patch,
     `HeatKernel.ClassicalGroups.Polar.Model.fundamental,
     `HeatKernel.ClassicalGroups.Polar.Model.bottom_hessian,
     `HeatKernel.ClassicalGroups.Polar.Model.bottom_deriv]
