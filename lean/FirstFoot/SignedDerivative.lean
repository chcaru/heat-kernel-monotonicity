/-
The derivative of the turn score is locally integrable even when its sign is unknown.
-/
import FirstFoot.SignedRate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

variable {m j : ℕ} {y a b : ℝ}

theorem locally {f : ℝ → ℝ} (h : ∀ t, 0 < t → BoundedAt (deriv f) t) :
    LocallyIntegrableOn (deriv f) (Ioi 0) volume := by
  intro t ht
  obtain ⟨C,hC⟩ := h t ht
  obtain ⟨l,r,hl,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hC
  refine ⟨Ioo l r,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hl),
    IntegrableOn.of_bound measure_Ioo_lt_top (measurable_deriv f).aestronglyMeasurable C ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact hr hx

theorem integral_score (hm : 0 < m) (hj : 0 < j) (hD : y ∈ Ioo (0:ℝ) 1) :
    LocallyIntegrableOn (deriv (Mixed.indexedSlope m j y)) (Ioi 0) volume := by
  cases j with
  | zero => omega
  | succ p =>
    refine locally (fun t ht => ?_)
    have hm' : 0 < m := by omega
    have h := (level_bound p hm' ht hD).sub (bounded (continuousAt_const (y := -2*y)))
    refine h.congr ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    have hq := (windingLaw_spec hm' (show 0 < p+1 by omega) hu hD).1
    rw [(Mixed.mixed_from p hm hu hD.1 hD.2 hq).deriv,(Mixed.score_from p hm hu hD.1 hD.2 hq).deriv]
    ring

end SignedChange

end
end HeatKernel.FirstFoot
