/-
Choose a single closed collar and a single oscillation scale for all choices of the other endpoint.
-/
import PolarHeat.ChartDecay

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type} [MetricSpace Y]
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable [ProperSpace E] [CompactSpace Y]

omit [NormedSpace ℝ E] in
theorem costs (ho : IsOpen U) (hc : ContinuousOn (Function.uncurry D) (Set.univ ×ˢ U))
    (hP : IsCompact P) (hS : P ⊆ U) (hδ : 0 < δ) :
    ∃ (Q : Set E) (r M : ℝ), IsCompact Q ∧ Q ⊆ U ∧ 0 < r ∧
    ∀ (y : Y),∀ p ∈ P, D y p ≤ M ∧ closedBall p r ⊆ Q ∧
      ∀ z ∈ closedBall p r, D y p ≤ δ + D y z := by
  obtain ⟨u,hu,hs⟩ := hP.exists_cthickening_subset_open ho hS
  have ht : IsCompact (Set.univ ×ˢ cthickening u P : Set (Y × E)) :=
    isCompact_univ.prod hP.cthickening
  have hc' := hc.mono (Set.prod_mono_right hs)
  obtain ⟨M,hM⟩ := ht.exists_bound_of_continuousOn hc'
  obtain ⟨d,hd,hv⟩ := uniformContinuousOn_iff.mp (ht.uniformContinuousOn_of_continuous hc') δ hδ
  refine ⟨_,min u (d/2),M,hP.cthickening,hs,lt_min hu (half_pos hd),fun y p hp => ?_⟩
  have he : closedBall p (min u (d/2)) ⊆ cthickening u P :=
    (closedBall_subset_closedBall (min_le_left ..)).trans (closedBall_subset_cthickening hp u)
  have hb : (y,p) ∈ (Set.univ ×ˢ cthickening u P) :=
    ⟨trivial,he (mem_closedBall_self (lt_min hu (half_pos hd)).le)⟩
  refine ⟨(le_abs_self _).trans (hM (y,p) hb),he,fun z hz => ?_⟩
  have hm := hv (y,p) hb (y,z) ⟨trivial,he hz⟩ (by
    rw [Prod.dist_eq,max_lt_iff,dist_self,dist_comm]
    exact ⟨hd,((mem_closedBall.mp hz).trans (min_le_right ..)).trans_lt (half_lt_self hd)⟩)
  rw [Real.dist_eq] at hm
  exact sub_le_iff_le_add.mp (abs_lt.mp hm).2.le
end Stencil
end
end PolarHeat.Geometry
