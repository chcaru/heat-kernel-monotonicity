/-
The zero atom occurs in both closed half-lines. It contributes exactly the slope.
-/
import FirstFoot.SteinTail

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Laurent

open IntegerLaw

variable {f g : ℤ → ℝ}

theorem reverse_slope (he : ∀ k, g (-k) = f k) : Laurent.slope g = -Laurent.slope f := by
  have h : totalSum g = totalSum f := by
    rw [totalSum,← (Equiv.neg ℤ).tsum_eq g]
    simp only [Equiv.neg_apply,he,totalSum]
  rw [Laurent.slope,Laurent.slope,h,← neg_div, totalSum,← (Equiv.neg ℤ).tsum_eq (D g),
    totalSum,totalSum,← tsum_neg]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply,D,Int.cast_neg,he,neg_mul]

theorem reverse_stein (he : ∀ k, g (-k) = f k) (hf : Summable f) (hd : Summable (D f))
    (hg : Summable g) (hb : Summable (D g)) (hn : totalSum f ≠ 0) (h0 : f 0 = 1) :
    stein g = stein f - Laurent.slope f := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (stein_formula hg hb)
  rw [reverse_slope he] at h
  have hu : HasSum (fun k => (Laurent.slope f-k)*f k) 0 := by
    have hx := (hf.hasSum.mul_left (Laurent.slope f)).sub hd.hasSum
    change HasSum _ (Laurent.slope f*totalSum f-totalSum (D f)) at hx
    rw [Laurent.slope,div_mul_cancel₀ _ hn,sub_self] at hx
    refine hx.congr_fun fun k => ?_
    rw [sub_mul,Laurent.slope,D]
  have hv := ((stein_formula hf hd).sub (hasSum_ite_eq (0:ℤ) (Laurent.slope f))).sub hu
  rw [sub_zero] at hv
  refine h.unique (hv.congr_fun fun k => ?_)
  simp only [Function.comp_apply,Equiv.neg_apply,Int.cast_neg,he]
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · rw [if_neg (by omega),if_pos (by omega),if_neg (by omega)]
    ring
  · simp [h0]
  rw [if_pos (by omega),if_neg (by omega),if_neg (by omega)]
  ring

end Laurent

end
end HeatKernel.FirstFoot
