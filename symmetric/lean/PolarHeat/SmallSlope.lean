/-
A uniform elementary inequality for the cotangent test. The strict sign does not need transcendence.
-/
import PolarHeat.ThirdSlope

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section




lemma cot_small {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/4) :
    1/u - π^2*u/2 ≤ π*cot (π*u) := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu)
    ((mul_lt_mul_of_pos_left (by linarith : u < 1) pi_pos).trans_eq (mul_one _))
  have hb : 0 < 1 - (π*u)^2/2 := by
    have ht := mul_le_mul_of_nonneg_left hh pi_pos.le
    nlinarith [pi_lt_four,mul_pos pi_pos hu]
  calc
    _ = π * ((1 - (π*u)^2/2)/(π*u)) := by field_simp
    _ ≤ _ := by
      rw [cot_eq_cos_div_sin]
      exact mul_le_mul_of_nonneg_left (div_le_div₀
        (hb.le.trans one_sub_sq_div_two_le_cos) one_sub_sq_div_two_le_cos
        hs (sin_le (mul_pos pi_pos hu).le)) pi_pos.le

lemma small_slope {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/4) :
    (1/u-1)*fSlope u - fSlope (1-u) < 0 := by
  have hp : 0 < 1-u := by linarith
  have ht : π^2*u*(1-u) < 2 := by
    have he : u*(1-u) ≤ 3/16 := by nlinarith
    have hb : π^2 < 10 := by nlinarith [pi_lt_d2,pi_pos]
    nlinarith [mul_lt_mul_of_pos_right hb (mul_pos hu hp)]
  have hc : cot (π-π*u) = -cot (π*u) := by
    rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub,neg_div]
  rw [fSlope,fSlope,mul_sub π,mul_one,hc]
  apply lt_of_mul_lt_mul_left _ hu.le
  rw [mul_zero]
  calc
    _ = 1/u - π*cot (π*u) - 1/(1-u) := by field_simp;ring
    _ < 0 := by
      have hb : π^2*u/2 < 1/(1-u) := by rw [lt_div_iff₀ hp];linarith
      linarith [cot_small hu hh]

lemma rank_slope {n : ℕ} (hn : 4 ≤ n) :
    ((n:ℝ)-2)*fSlope (1/((n:ℝ)-1)) - fSlope (1-1/((n:ℝ)-1)) < 0 := by
  by_cases he : n = 4
  · subst n
    have ht := third_sign
    norm_num at ht ⊢
    exact ht
  have hr : 5 ≤ (n:ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
  have hb : 0 < (n:ℝ)-1 := by linarith
  have he := small_slope (one_div_pos.mpr hb) (one_div_le_one_div_of_le (by norm_num) (by linarith))
  rwa [one_div_one_div,sub_sub,one_add_one_eq_two] at he
end
end PolarHeat
