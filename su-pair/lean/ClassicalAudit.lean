/-
Run with lake env lean ClassicalAudit.lean. Nothing in this file is
imported by the proof library. Print the statements' axiom dependencies
and inspect every declaration, including private and generated ones.
-/
import ClassicalGroups
import ProofAudit

#print axioms HeatKernel.ClassicalGroups.Family.radial_flow
#print axioms HeatKernel.ClassicalGroups.Family.radial_strict
#print axioms HeatKernel.ClassicalGroups.Family.compare_trace
#print axioms HeatKernel.ClassicalGroups.Polar.SO_iff
#print axioms HeatKernel.ClassicalGroups.Polar.Sp_iff
#print axioms HeatKernel.ClassicalGroups.Polar.specialOrthogonal
#print axioms HeatKernel.ClassicalGroups.Polar.compactSymplectic
#print axioms HeatKernel.ClassicalGroups.Polar.Model.metric_topology
#print axioms HeatKernel.ClassicalGroups.Polar.Model.intrinsic
#print axioms HeatKernel.ClassicalGroups.Polar.Model.every_isometry
#print axioms HeatKernel.ClassicalGroups.Polar.Model.haar_weyl
#print axioms HeatKernel.ClassicalGroups.Polar.Model.fundamental
#print axioms HeatKernel.ClassicalGroups.Polar.Model.unique
#print axioms HeatKernel.ClassicalGroups.Polar.Model.stationary
#print axioms HeatKernel.ClassicalGroups.Polar.Model.conj_iff
#print axioms HeatKernel.ClassicalGroups.Polar.Model.order
#print axioms HeatKernel.ClassicalGroups.Polar.Model.minimum_iff
#print axioms HeatKernel.ClassicalGroups.Polar.Model.minimum_orbit
#print axioms HeatKernel.ClassicalGroups.Polar.Model.bott
#print axioms HeatKernel.ClassicalGroups.Polar.Model.index
#print axioms HeatKernel.ClassicalGroups.Polar.Model.bottom_deriv
#print axioms HeatKernel.ClassicalGroups.Polar.Model.trace_levels
#print axioms HeatKernel.FirstFoot.Triangle.trace_bounds
#print axioms HeatKernel.FirstFoot.Triangle.critical
#print axioms HeatKernel.FirstFoot.Triangle.minima
#print axioms HeatKernel.FirstFoot.Triangle.saddle
#print axioms HeatKernel.FirstFoot.Triangle.count
#print axioms HeatKernel.FirstFoot.Triangle.radial_zeros
#print axioms HeatKernel.FirstFoot.Triangle.H_full
#print axioms HeatKernel.FirstFoot.Triangle.index
#print axioms HeatKernel.FirstFoot.Triangle.bott
#print axioms HeatKernel.FirstFoot.Triangle.projective_plane
#print axioms HeatKernel.FirstFoot.Triangle.trace_levels
#print axioms HeatKernel.FirstFoot.Transitions.two_growing
#print axioms HeatKernel.FirstFoot.Transitions.three_growing
#print axioms HeatKernel.FirstFoot.Transitions.degree_four
#print axioms HeatKernel.FirstFoot.Winding.Row.coefficient_identity
#print axioms HeatKernel.FirstFoot.Winding.coefficient_power
#print axioms HeatKernel.FirstFoot.Winding.zeros_and_product
#print axioms HeatKernel.FirstFoot.Winding.bernoulli
#print axioms HeatKernel.FirstFoot.Ensemble.translated
#print axioms HeatKernel.FirstFoot.Ensemble.move_strict
#print axioms HeatKernel.FirstFoot.Ensemble.second_ratio
#print axioms HeatKernel.FirstFoot.Ensemble.criterion
#print axioms HeatKernel.FirstFoot.Ensemble.first_test
#print axioms HeatKernel.FirstFoot.Ensemble.symmetric_variance
#print axioms HeatKernel.FirstFoot.Ensemble.middle
#print axioms HeatKernel.FirstFoot.EdgeJets.central_transition
#print axioms HeatKernel.FirstFoot.Branches.local_orbits
#print axioms HeatKernel.FirstFoot.EarlyPeak.all_times
#print axioms HeatKernel.FirstFoot.Layer.shortest
#print axioms HeatKernel.FirstFoot.Layer.radial_deriv
#print axioms HeatKernel.FirstFoot.Layer.perpendicular_foot
#print axioms HeatKernel.FirstFoot.Layer.edge_profile
#print axioms HeatKernel.FirstFoot.Layer.bounded_radial
#print axioms HeatKernel.FirstFoot.Layer.foot_amplitude
#print axioms HeatKernel.FirstFoot.Layer.optimal_edge
#print axioms HeatKernel.FirstFoot.CentralCheck.Bounds.chain
#print axioms HeatKernel.FirstFoot.CentralCheck.Bounds.all_small
#print axioms HeatKernel.FirstFoot.CentralCheck.Bounds.first_center
#print axioms HeatKernel.FirstFoot.LateTime.Finite.few_late
#print axioms HeatKernel.FirstFoot.Spectral.radial_asymptotic
#print axioms HeatKernel.FirstFoot.Spectral.fixed_witness
#print axioms HeatKernel.FirstFoot.Spectral.edge_limit
#print axioms HeatKernel.FirstFoot.Cold.beta_pos
#print axioms HeatKernel.FirstFoot.Cold.fixed_degree
#print axioms HeatKernel.FirstFoot.Cold.scaled_rise
#print axioms HeatKernel.FirstFoot.Bridge.bound_slope
#print axioms HeatKernel.FirstFoot.Cover.spread
#print axioms HeatKernel.FirstFoot.Cover.simply_connected
#print axioms HeatKernel.FirstFoot.Cover.local_distance
#print axioms HeatKernel.FirstFoot.Cover.universal
#print axioms HeatKernel.FirstFoot.Cover.cover_result
#print axioms HeatKernel.FirstFoot.Cover.antipodal_fiber
#print axioms HeatKernel.FirstFoot.Cover.distinct_lifts
#print axioms HeatKernel.FirstFoot.SmallRanks.main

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
  auditProject [`FirstFoot, `MatrixHeat, `MetricHeat, `CommonRay, `SmallRanks, `ClassicalGroups]
  requireProofUses `HeatKernel.ClassicalGroups.Polar.specialOrthogonal
    [`HeatKernel.ClassicalGroups.Polar.Model.intrinsic,
     `HeatKernel.ClassicalGroups.Polar.Model.every_isometry,
     `HeatKernel.ClassicalGroups.Polar.Model.unique,
     `HeatKernel.ClassicalGroups.Polar.Model.fundamental,
     `HeatKernel.ClassicalGroups.Family.radial_strict]
  requireProofUses `HeatKernel.ClassicalGroups.Polar.compactSymplectic
    [`HeatKernel.ClassicalGroups.Polar.Model.intrinsic,
     `HeatKernel.ClassicalGroups.Polar.Model.every_isometry,
     `HeatKernel.ClassicalGroups.Polar.Model.unique,
     `HeatKernel.ClassicalGroups.Polar.Model.fundamental,
     `HeatKernel.ClassicalGroups.Family.radial_strict]
  requireProofUses `HeatKernel.FirstFoot.Transitions.degree_four
    [`HeatKernel.FirstFoot.Transitions.time_four,
     `HeatKernel.ClassicalGroups.Polar.Model.bottom_deriv]
  requireProofUses `HeatKernel.FirstFoot.Cover.cover_result
    [`HeatKernel.FirstFoot.Cover.simply_connected,
     `HeatKernel.FirstFoot.Cover.onto,
     `HeatKernel.FirstFoot.Cover.is_covering,
     `HeatKernel.FirstFoot.Cover.local_distance,
     `HeatKernel.ClassicalGroups.Polar.specialOrthogonal,
     `HeatKernel.FirstFoot.MetricHeat.rise]
  requireProofUses `HeatKernel.FirstFoot.CentralCheck.Bounds.first_center
    [`HeatKernel.FirstFoot.EarlyPeak.all_times,
     `HeatKernel.FirstFoot.CentralCheck.Bounds.chain,
     `HeatKernel.FirstFoot.LateTime.Finite.few_late,
     `HeatKernel.FirstFoot.Branches.classify,
     `HeatKernel.FirstFoot.Branches.isolated_group,
     `HeatKernel.FirstFoot.CentralCheck.Degree5.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree5.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree5.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree6.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree6.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree6.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree7.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree7.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree7.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree8.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree8.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree8.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree9.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree9.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree9.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree10.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree10.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree10.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree11.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree11.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree11.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree12.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree12.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree12.endpoints,
     `HeatKernel.FirstFoot.CentralCheck.Degree13.verified,
     `HeatKernel.FirstFoot.CentralCheck.Degree13.uniform,
     `HeatKernel.FirstFoot.CentralCheck.Degree13.endpoints]
  requireProofUses `HeatKernel.FirstFoot.Spectral.fixed_witness
    [`HeatKernel.FirstFoot.Spectral.radial_asymptotic]
  requireProofUses `HeatKernel.FirstFoot.Layer.perpendicular_foot
    [`HeatKernel.FirstFoot.Central.projection]
