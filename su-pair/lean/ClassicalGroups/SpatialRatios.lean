/-
Certified ratios of the normalized edge coefficients through order four.
-/
import ClassicalGroups.SpatialError

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}


theorem cost_head (w : Range (m+1) T) (hq : q ≤ 4) :
    (↑(m+q).factorial:ℝ)/(2*T)^(m+q) * 12^q ≤
      16 * (↑(m+1:ℕ)/(2*(T-1)))^m := by
  have ht := w.pos
  have hn := w.real
  have hp : 0 < T-1 := by linarith [w.size]
  have he : (↑(m+q).factorial:ℝ) ≤ (↑(m+1:ℕ):ℝ)^m * (↑(m+q:ℕ):ℝ)^q := by
    have h : (m+q).factorial = m.factorial * (m+q).descFactorial q := by
      simpa only [Nat.add_sub_cancel] using (Nat.factorial_mul_descFactorial
        (by omega : q ≤ m+q)).symm
    rw [h];exact_mod_cast Nat.mul_le_mul ((Nat.factorial_le_pow m).trans
      (Nat.pow_le_pow_left (by omega : m ≤ m+1) m)) (Nat.descFactorial_le_pow _ _)
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity))
    (by positivity)) ?_
  rw [pow_add,div_mul_eq_mul_div,mul_assoc,← mul_pow,← div_mul_div_comm,← div_pow,← div_pow,
    mul_comm]
  have hv : (↑(m+q:ℕ):ℝ)*12/(2*T) ≤ 2 := by
    have h : (↑(m+q:ℕ):ℝ) ≤ ↑(m+1:ℕ) + (3:ℝ) := by exact_mod_cast (show m+q ≤ m+1+3 by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith [w.rank]
  refine mul_le_mul ((pow_le_pow_left₀ (by positivity) hv q).trans ?_) ?_
    (by positivity) (by norm_num)
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq).trans (by norm_num)
  gcongr;linarith

theorem core_error (w : Range (m+1) T) (hq : 0 < q) (he : q ≤ 4) :
    |core m T (m+q) - P (m+q) m T| ≤ small (m+1) := by
  have ht := w.pos
  have h := mul_le_mul_of_nonneg_right (cost_head w he)
    (by positivity : 0 ≤ exp (exponent T)*exp ↑(m+1:ℕ))
  refine (core_start w hq).trans (le_trans ?_ (small_error w))
  have hh := mul_le_mul_of_nonneg_right (by nlinarith [w.size] : 16 ≤ T^2) (error_pos w).le
  rw [error,Nat.add_sub_cancel] at *
  linarith

theorem core_pos (w : Range (m+1) T) (hq : 0 < q) (he : q ≤ 4) : 0 < core m T (m+q) := by
  have hh : 10000*small (m+1) ≤ P (m+q) m T := by
    rw [small,Nat.add_sub_cancel,mul_div_cancel₀ _ (by norm_num)]
    exact cover w (by omega) (by omega)
  linarith [(abs_le.mp (core_error w hq he)).1,small_pos (m+1)]

theorem core_ratio (w : Range (m+1) T) (hq : 0 < q) (he : q ≤ 3) :
    0.89*core m T (m+q) ≤ core m T (m+(q+1)) ∧
    core m T (m+(q+1)) ≤ 1.001*core m T (m+q) := by
  have h := abs_le.mp (core_error w hq (by omega))
  have h' := abs_le.mp (core_error w (by omega : 0 < q+1) (by omega))
  have hh : 10000*small (m+1) ≤ P (m+q) m T := by
    rw [small,Nat.add_sub_cancel,mul_div_cancel₀ _ (by norm_num)]
    exact cover w (by omega) (by omega)
  have hl := price w (show m+q ≤ m+1+3 by omega) (show m ≤ m+1 by omega)
  have hu := (step_bound w (show m+q ≤ m+1+3 by omega) (show m ≤ m+1+3 by omega)).2.2
  rw [← add_assoc] at h' ⊢
  constructor <;> linarith [small_pos (m+1)]
end
end HeatKernel.FirstFoot.EarlyPeak
