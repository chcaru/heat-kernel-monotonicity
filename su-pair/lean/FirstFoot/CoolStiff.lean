/-
A uniform lower bound on the stiffness of a pair of reflected images.
-/
import FirstFoot.JetTriple

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {T x y : ℝ}

theorem split_stiffness (hx : 0 < x) :
    stiffness x = 3 / (2*sinh (x/2)^4) + 1 / sinh (x/2)^2 := by
  have hp : 0 < sinh (x/2) := sinh_pos_iff.mpr (half_pos hx)
  unfold stiffness
  field_simp

theorem reciprocal_pair {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : a*b ≤ c^2) : 2*(1/c^2) ≤ 1/a^2 + 1/b^2 := by
  have h : 1/c^2 ≤ 1/(a*b) := one_div_le_one_div_of_le (by positivity) he
  refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) ?_
  field_simp
  nlinarith only [sq_nonneg (a-b)]

theorem sinh_pair (h : x+y = 2*T) :
    sinh (x/2)*sinh (y/2) ≤ sinh (T/2)^2 := by
  have he := cosh_add (x/2) (y/2)
  rw [← add_div,h,mul_div_cancel_left₀ _ two_ne_zero] at he
  have hd := cosh_two_mul (T/2)
  rw [mul_div_cancel₀ _ two_ne_zero,cosh_sq] at hd
  linarith only [he,hd,cosh_sub (x/2) (y/2),one_le_cosh (x/2-y/2)]

theorem paired (hx : 0 < x) (hy : 0 < y) (h : x+y = 2*T) :
    2*stiffness T ≤ stiffness x + stiffness y := by
  have ht : 0 < T := by linarith
  have ha := sinh_pos_iff.mpr (half_pos hx)
  have hb := sinh_pos_iff.mpr (half_pos hy)
  have h2 := reciprocal_pair ha hb (sinh_pair h)
  have h4 := reciprocal_pair (pow_pos ha 2) (pow_pos hb 2) (c := sinh (T/2)^2)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_pos ha hb).le (sinh_pair h) _)
  rw [split_stiffness hx,split_stiffness hy,split_stiffness ht]
  rw [← pow_mul,← pow_mul,← pow_mul] at h4
  norm_num only [Nat.reduceMul] at h4
  simp only [mul_inv,div_eq_mul_inv] at h2 h4 ⊢
  linarith only [h2,h4]

end Cooling

end
end HeatKernel.FirstFoot
