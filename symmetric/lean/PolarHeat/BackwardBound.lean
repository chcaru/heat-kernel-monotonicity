/-
Control the whole short integration interval by the terminal Gaussian integral.
-/
import PolarHeat.StratumJet

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open Riemann

variable {a b c u s t C M L T : ℝ} {f g p q : ℝ → ℝ}

lemma slope_bound (h : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ u ∈ Ioo a b, HasDerivAt f (g u) u)
    (hb : ∀ u ∈ Ioo a b, |g u| ≤ C) :
    |f b - f a| ≤ C * (b-a) := by
  rcases h.eq_or_lt with rfl|he
  · simp
  obtain ⟨x,hx,hy⟩ := exists_hasDerivAt_eq_slope f g he hc hd
  have h := hb x hx
  rwa [hy,abs_div,abs_of_pos (sub_pos.mpr he),div_le_iff₀ (sub_pos.mpr he)] at h

/-- Bound the whole backwards integral from just its terminal value.
Time runs over [0,T] and the residual has a small relative bound. -/
lemma absorb_terminal (ht : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ u ∈ Ioo 0 T, HasDerivAt f (g u) u)
    (hb : ∀ u ∈ Ioo 0 T, |g u| ≤ L * (|f u| + 1)) (hl : 0 ≤ L) (hs : L*T ≤ 1/2)
    (hm : |f T| ≤ M) : ∀ u ∈ Icc 0 T, |f u| ≤ 2*M+1 := by
  obtain ⟨a,ha,h⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr ht⟩ hc.abs
  have he : |f T - f a| ≤ L * (|f a|+1) * (T-a) := by
    refine slope_bound ha.2 (hc.mono (Icc_subset_Icc_left ha.1)) (fun x hx =>
      hd x (Ioo_subset_Ioo_left ha.1 hx)) ?_
    intro x hx
    have hv : x ∈ Ioo 0 T := ⟨ha.1.trans_lt hx.1,hx.2⟩
    exact (hb x hv).trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (show |f x| ≤ |f a| from h (Ioo_subset_Icc_self hv)) 1) hl)
  have hv : |f a| - |f T| ≤ |f T - f a| := by rw [abs_sub_comm];exact abs_sub_abs_le_abs_sub ..
  have hi : L * (T-a) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ ha.1) hl).trans hs
  intro u hu
  exact (show |f u| ≤ |f a| from h hu).trans (by
    linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ |f a|+1 by positivity)])
end
end PolarHeat.Stratum
