/-
Assemble path homotopies in a product of simply connected metric spaces.
-/
import Mathlib.Analysis.Normed.Lp.PiLp
import PolarHeat.UniformLocalCover
import PolarHeat.MetricProduct

open Filter Set Metric Function Finset Real
open scoped Topology

namespace PolarHeat
noncomputable section

namespace MetricProduct
variable {ι : Type} [Fintype ι] {A B : ι → Type} [∀ i, MetricSpace (A i)]
    [∀ i, MetricSpace (B i)] {X : Type} [MetricSpace X]

omit [Fintype ι] in
theorem simply_connected (h : ∀ i, SimplyConnectedSpace (A i)) :
    SimplyConnectedSpace (PiLp 2 A) := by
  haveI := h
  rw [(PiLp.homeomorph 2 A).toHomotopyEquiv.simplyConnectedSpace_iff]
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance,?_⟩
  intro x y p q
  let t := fun i => Classical.choice (SimplyConnectedSpace.paths_homotopic
    (p.map (continuous_apply i)) (q.map (continuous_apply i)))
  exact ⟨{
    toFun := fun z i => t i z
    continuous_toFun := continuous_pi (fun i => (t i).continuous)
    map_zero_left := fun a => funext (fun i => (t i).apply_zero a)
    map_one_left := fun a => funext (fun i => (t i).apply_one a)
    prop' := fun a b hb => funext (fun i => (t i).prop' a b hb) }⟩

end MetricProduct
end
end PolarHeat
