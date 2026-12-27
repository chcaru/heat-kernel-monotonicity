/-
Two one-sided derivative tests for the pointwise ordering of velocities.
-/
import FirstFoot.GapDefect

open Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

variable {v f g : ℝ → ℝ} {T a : ℝ}

theorem increase (hd : HasDerivAt g a T) (ha : 0 < a) :
    ∃ b > T, ∀ t ∈ Ioo T b, g T < g t := by
  have he := hd.tendsto_slope_zero_right.eventually (eventually_gt_nhds ha)
  obtain ⟨d,hd0,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨T+d,lt_add_of_pos_right T hd0,?_⟩
  intro t ht
  have hv := hu (show t-T ∈ Ioo 0 d from ⟨sub_pos.mpr ht.1,by linarith only [ht.2]⟩)
  change 0 < (t-T)⁻¹ • (g (T+(t-T))-g T) at hv
  rw [add_sub_cancel,smul_eq_mul] at hv
  exact sub_pos.mp (pos_of_mul_pos_right hv (inv_nonneg.mpr (sub_pos.mpr ht.1).le))

theorem ordered_derivative (ht : 0 < T)
    (hm : MonotoneOn v (Ici 0)) (hv : HasDerivAt v a T) : 0 ≤ a := by
  refine ge_of_tendsto hv.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  have hp : 0 < t := h
  have hh := le_add_of_nonneg_right (a := T) hp.le
  exact smul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr
    (hm ht.le (ht.le.trans hh) hh))

theorem strict_velocity (ht : 0 < T)
    (hn : ∀ t, 0 < t → v t ≤ 0) (hv : ∀ t, 0 < t → HasDerivAt v (f t) t)
    (he : v T = 0) (hg : HasDerivAt g a T) (ha : 0 < a)
    (hb : ∀ t, T < t → g t-g T ≤ f t-f T) : False := by
  have hm : IsLocalMax v T := by
    filter_upwards [lt_mem_nhds ht] with t h
    exact (hn t h).trans he.ge
  have hz := hm.hasDerivAt_eq_zero (hv T ht)
  obtain ⟨b,hb',hh⟩ := increase hg ha
  obtain ⟨u,hu,hd⟩ := exists_hasDerivAt_eq_slope v f hb'
    (fun t h => (hv t (ht.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun t h => hv t (ht.trans h.1))
  have hf : 0 < f u := by linarith only [hh u hu,hb u hu.1,hz]
  rw [hd,he,sub_zero] at hf
  exact hf.not_ge (div_nonpos_of_nonpos_of_nonneg (hn b (ht.trans hb')) (sub_pos.mpr hb').le)

end GapOrder

end
end HeatKernel.FirstFoot
