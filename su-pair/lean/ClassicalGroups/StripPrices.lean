/-
Taking either energy estimate uniformly throughout an interval.
-/
import ClassicalGroups.StripCost

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

variable {w x q a : ℝ}

theorem Holds.pole (h : Holds F n t) (hw : 0 ≤ w)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6)
    (h' : F.hi.value ≤ 6)
    (hp : 12*w*(1+2*q+2*band q)*F.L ≤ ((F.L:ℝ)^2-1)*(6-F.hi.value)) :
    Sufficient n t w := by
  have hi := h.positive
  have hn : 0 < (F.L:ℝ) := by linarith [h.least_real]
  have hb : 1/(n:ℝ) ≤ 1/F.L := one_div_le_one_div_of_le hn h.le_n
  have hc : ((F.L:ℝ)-1/F.L) ≤ (n:ℝ)-1/n := sub_le_sub h.le_n hb
  have hd : 0 ≤ (F.L:ℝ)-1/F.L := by field_simp;nlinarith [h.least_real]
  apply Or.inl
  apply pole_cover ⟨0,hi⟩ h.pos hq hu hw
  refine le_trans ?_ (mul_le_mul hc (sub_le_sub_left h.upper 6) (sub_nonneg.mpr h') (hd.trans hc))
  apply le_of_mul_le_mul_right _ hn
  field_simp
  linarith only [hp]

theorem Holds.marked (h : Holds F n t) (hx : x ≤ gap n t) (hx' : 0 ≤ x) (ha : a ≤ rate n t)
    (h1 : 5.5 ≤ F.lo.value) {z : ℝ} (hz : z ≤ exp (-F.hi.value)) (hz' : 0 ≤ z)
    (hp : 1-a*x ≤ (0.94*F.L*F.lo.value*z-w)*(2*F.L)) : Sufficient n t w := by
  have hi := h.positive
  have ht := h.pos
  have hn : 0 < (F.L:ℝ) := by linarith [h.least_real]
  have hr : fraction n t ≤ 1-a*x := by
    linarith only [secant_down hi ht,mul_le_mul ha hx hx' (rate_pos hi ht).le]
  have hh : fraction n t/(2*n) ≤ 0.94*F.L*F.lo.value*z-w := by
    rw [div_le_iff₀ (by positivity)]
    refine (hr.trans hp).trans (mul_le_mul_of_nonneg_left (by linarith [h.le_n]) ?_)
    exact (pos_of_mul_pos_left ((fraction_pos hi ht).trans_le (hr.trans hp)) (by positivity)).le
  have he : 0.94*F.L*F.lo.value*z ≤ 0.94*n*(n*t)*exp (-(n*t)) := by
    have := h.le_n
    have := h.lower
    have h0 : 0 ≤ F.lo.value := by linarith
    have := hz.trans (exp_le_exp.mpr (neg_le_neg h.upper))
    gcongr
  apply Or.inr
  exact le_trans (by linarith only [he,hh]) (Improved.move_price hi ht (h1.trans h.lower))

end Strip
end
end HeatKernel.FirstFoot.Ensemble
