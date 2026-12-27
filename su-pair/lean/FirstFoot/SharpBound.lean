/-
Absorb all other windings by two real tilts. The estimate includes the differentiated contrast.
-/
import FirstFoot.SharpSpread

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {m : ℕ} {t y : ℝ} {k : ℤ}

def guardSum (m : ℕ) (t y : ℝ) (k : ℤ) :=
  (48/pace y)*exp (-(pace y/4)*t)*(mass m t y y k + mass m t y (1-pace y/4) k)

theorem single_bound (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    {a b : ℝ} (hk : pace y + pace y*|(k:ℝ)|/8 + k*a ≤ -(pace y/4) + k*b) :
    exp (pace y*t) * (6*t*|(k:ℝ)| * mass m t y a k) ≤ (48/pace y)*exp (-(pace y/4)*t) * mass m t y b k := by
  have hc := pace_pos hu
  have hp : 6*t*|(k:ℝ)| ≤ (48/pace y)*exp (pace y*t*|(k:ℝ)|/8) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [add_one_le_exp (pace y*t*|(k:ℝ)|/8)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (mass_pos hm ht hy hu k a).le) (exp_pos _).le).trans ?_
  rw [mass,mass]
  have he : exp (pace y*t) * exp (pace y*t*|(k:ℝ)|/8) * exp ((y^2+k*a)*t) ≤
      exp (-(pace y/4)*t) * exp ((y^2+k*b)*t) := by
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk ht.le]
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (Edge.coeff_pos hm ht hy hu k).le)
    (by positivity : 0 ≤ 48/pace y)
  linarith only [hb]

theorem bound (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hk : k ≠ 1)
    {p : ℝ} (hp : |p| ≤ 6*t*|(k:ℝ)|) :
    exp (pace y*t) * |p * diff m t y k| ≤ guardSum m t y k := by
  have hc := pace_pos hu
  rw [guardSum,mul_add,abs_mul]
  have h (a : ℝ) : 0 ≤ (48/pace y)*exp (-(pace y/4)*t)*mass m t y a k :=
    mul_nonneg (by positivity) (mass_pos hm ht hy hu _ _).le
  rcases le_or_gt k 0 with hl|hr
  · by_cases hz : k = 0
    · subst k
      have he := le_antisymm (diff_nonpos hm ht hy hu le_rfl) (diff_nonneg hm ht hy hu le_rfl)
      rw [he,abs_zero,mul_zero,mul_zero]
      exact add_nonneg (h _) (h _)
    have hn : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have ha : |diff m t y k| ≤ mass m t y (1-2*pace y) k := by
      rw [abs_of_nonpos (diff_nonpos hm ht hy hu hl),diff]
      linarith only [mass_pos hm ht hy hu k (1-pace y)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hp ha (abs_nonneg _) (by positivity))
      (exp_pos _).le).trans (le_add_of_le_of_nonneg (single_bound hm ht hy hu ?_) (h _))
    rw [abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)]
    have hx := mul_le_mul_of_nonneg_left hn hc.le
    have hv : y = 1-4*pace y := by unfold pace; ring
    linarith only [hx,hc,congrArg (fun u : ℝ => (k:ℝ)*u) hv]
  have hn : (2:ℝ) ≤ k := by exact_mod_cast (show (2:ℤ) ≤ k by omega)
  have ha : |diff m t y k| ≤ mass m t y (1-pace y) k := by
    rw [abs_of_nonneg (diff_nonneg hm ht hy hu hr.le),diff]
    exact sub_le_self _ (mass_pos hm ht hy hu _ _).le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hp ha (abs_nonneg _) (by positivity))
    (exp_pos _).le).trans (le_add_of_nonneg_of_le (h _) (single_bound hm ht hy hu ?_))
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ k)]
  linarith only [mul_le_mul_of_nonneg_left hn hc.le,hc]

end Sharp

end
end HeatKernel.FirstFoot
