/-
Trivializations of the tangent bundle agree exactly on chart overlaps.
-/
import PolarHeat.TorusSmooth

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas
variable (h : Atlas L)
include h


variable [IsManifold 𝓘(ℝ,E) ∞ (Flat L)]

lemma coord {a b z : Flat L} (ha : z ∈ (chartAt E a).source)
    (hb : z ∈ (chartAt E b).source) :
    (tangentBundleCore 𝓘(ℝ,E) (Flat L)).coordChange (achart E a) (achart E b) z =
      ContinuousLinearMap.id ℝ E := by
  rw [tangentBundleCore_coordChange_achart]
  have he := h.changeAt (chart_mem_atlas E a) (chart_mem_atlas E b)
    ((chartAt E a).map_source ha) (by rwa [(chartAt E a).left_inv ha])
  simpa only [extChartAt,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ] using! he.2

lemma tangentMap {a z : Flat L} (hz : z ∈ (chartAt E a).source) :
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ z =
      (ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz]
  exact h.coord (mem_chart_source E _) hz

lemma tangentInv {a z : Flat L} (hz : z ∈ (chartAt E a).source) :
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ z =
      (ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hz]
  exact h.coord hz (mem_chart_source E _)

end Atlas
end
end PolarHeat.Riemann.Torus
