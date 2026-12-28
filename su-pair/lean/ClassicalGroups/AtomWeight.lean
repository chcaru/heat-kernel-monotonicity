/-
Uniform absolute coefficient bounds for one entry, including both factorial and binomial factors.
-/
import ClassicalGroups.PackedResidue

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

theorem site_bound (i : Fin 11) : |(Plan.shift i.val:ℝ)| ≤ 5 := by
  rw [← Int.cast_abs]
  exact_mod_cast (show |Plan.shift i.val| ≤ 5 by unfold Plan.shift;rw [abs_le];constructor <;> omega)

theorem term_bound {k : ℤ} (hk : |(k:ℝ)| ≤ 5) (hq : q ≤ 16) (r i : ℕ) :
    |(entry q r k i:ℝ)| ≤ (r.choose i:ℝ)*5^(r-i) * (den q * 5^q * 8) := by
  have he : (2:ℝ)^(q-i)/(q-i).factorial ≤ 8 := by
    have h := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2
    rw [← exp_nat_mul] at h
    norm_num at h
    exact (pow_div_factorial_le_exp _ (by norm_num : (0:ℝ) ≤ 2) (q-i)).trans (by linarith)
  rw [show (entry q r k i:ℝ) = r.choose i*(k:ℝ)^(r-i)*(-k:ℝ)^(q-i)*
    (unit q (q-i):ℝ) by simp [entry],abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (r.choose i)),unit_eq hq (Nat.sub_le q i)]
  rw [abs_of_nonneg (show 0 ≤ (den q:ℝ)*2^(q-i)/(q-i).factorial by positivity)]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hk (r-i)
  have h2 := (pow_le_pow_left₀ (abs_nonneg _) hk (q-i)).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (Nat.sub_le _ _))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)) (by positivity))
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ (r.choose i:ℝ)*5^(r-i)*5^q*den q by positivity)]

theorem weight_entry (i : Fin 11) (hq : q ≤ 16) (r : ℕ) :
    ∑ j : Fin 17, |(atom q r (Plan.shift i.val) j.val:ℝ)| ≤
      6^r * (den q * 5^q * 8) := by
  have hh : ∑ j ∈ range 17, (r.choose j:ℝ)*5^(r-j) ≤ 6^r := by
    rw [show (6:ℝ) = 1+5 by norm_num,add_pow,
      sum_subset (s₂:=range (max 17 (r+1))) (range_mono (le_max_right _ _))
        (by intro k _ hk;simp [Nat.choose_eq_zero_of_lt (by simp at hk;omega : r < k)])]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left 17 (r+1)))
      (fun _ _ _ => by positivity)).trans_eq ?_
    exact sum_congr rfl fun j _ => by rw [one_pow,one_mul,mul_comm]
  rw [Fin.sum_univ_eq_sum_range (fun j => |(atom q r (Plan.shift i.val) j:ℝ)|)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [atom]
  split
  · exact term_bound (site_bound i) hq r j
  simp;positivity
end
end HeatKernel.FirstFoot.CentralCheck
