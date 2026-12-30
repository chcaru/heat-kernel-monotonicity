/-
Present all nearby counting averages with a single family of continuous local inverses.
-/
import PolarHeat.FiniteFibres

open Filter Metric Bundle
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Fibre
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}
    [CompactSpace X] (c : LocalCover p)

theorem local_sheets (y : Y) :
    letI := count c y
    ∃ q : (p ⁻¹' {y}) → Y → X, (∀ i, ContinuousAt (q i) y) ∧
      (∀ i, p ∘ q i =ᶠ[𝓝 y] id) ∧
      ∀ᶠ z in 𝓝 y, ∀ g : X → ℝ, mean c g z =
        (Fintype.card (p ⁻¹' {y}) : ℝ)⁻¹ * ∑ i, g (q i z) := by
  letI := count c y
  haveI := inhabited c y
  let e := (c.2.1 y).toTrivialization
  have hy : y ∈ e.baseSet := (c.2.1 y).mem_toTrivialization_baseSet
  refine ⟨fun i z => e.toOpenPartialHomeomorph.symm (z,i),fun i => ?_,fun i => ?_,?_⟩
  · exact (e.toOpenPartialHomeomorph.symm.continuousAt (e.mem_target.mpr hy)).comp
      (continuousAt_id.prodMk continuousAt_const)
  · filter_upwards [e.open_baseSet.mem_nhds hy] with z hz using e.proj_symm_apply' hz
  filter_upwards [e.open_baseSet.mem_nhds hy] with z hz g
  exact mean_eq c g (e.preimageSingletonHomeomorph hz).symm.toEquiv

end Fibre
end
end PolarHeat.Riemann
