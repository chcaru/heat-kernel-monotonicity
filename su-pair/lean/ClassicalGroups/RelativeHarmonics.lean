/-
A bound on the odd frequencies relative to the first from the winding law.
-/
import ClassicalGroups.Secants

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {q : ℝ}

theorem ratio_pair (b : Fin n) (ht : 0 < t) (k : ℕ) :
    pair n t k / amplitude n 0 t 0 = coefficient b t k := by
  simp only [pair,harmonic,amplitude,lattice,rate,coefficient,spectrum_zero b ht,Complex.ofReal_re,
    scalar_zero]
  congr 3
  push_cast;ring

theorem pair_small (b : Fin n) (ht : 0 < t) (hq : exp (-rate n t) ≤ q) (k : ℕ) (hn : 0 < k) :
    pair n t k ≤ pair n t 1 * q^(k*(k-1)) := by
  have hp : 0 < amplitude n 0 t 0 := by
    rw [amplitude,spectrum_zero b ht,Complex.ofReal_re]
    exact MatrixHeat.density_pos (Fin.pos b) ht _
  rw [← div_le_div_iff_of_pos_right hp,mul_div_right_comm,ratio_pair b ht,ratio_pair b ht,
    Int.natCast_one]
  have hh : coefficient b t k ≤ q^(k^2) := by
    rw [← ratio_pair b ht,div_le_iff₀ hp,mul_comm]
    exact (le_abs_self _).trans (harmonic_nat (Fin.pos b) ht 0 hq k)
  rcases le_total (coefficient b t 1) (q^k) with h|h
  · refine (coefficient_power b ht k).trans ?_
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hn,pow_succ,mul_comm]
    rw [pow_mul,Nat.pred_eq_sub_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Row.coefficient_pos b ht 1).le h _)
      (Row.coefficient_pos b ht 1).le
  have hq' := (exp_pos _).le.trans hq
  rw [show k^2 = k+k*(k-1) by rw [Nat.mul_sub_left_distrib,Nat.mul_one,sq, Nat.add_sub_of_le (Nat.le_mul_of_pos_right k hn)], pow_add] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h (by positivity))


theorem tail_factor (h0 : 0 ≤ q) (hu : q ≤ 0.6) (i : ℕ) :
    (↑(i+3:ℕ):ℝ)^2*q^((i+3)*(i+3-1)) ≤ 9*q^6*0.1^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ (0.1:ℝ),← mul_assoc,show i+1+3=i+3+1 by omega,
      show (i+3+1)*(i+3+1-1)=(i+3)*(i+3-1)+2*(i+3) by
        rw [Nat.add_sub_cancel];simp only [show i+3-1=i+2 by omega];ring,pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 0.1))
    have hh : q^(2*(i+3)) ≤ 0.05 := calc
      _ ≤ q^6 := pow_le_pow_of_le_one h0 (by linarith) (by omega)
      _ ≤ (0.6:ℝ)^6 := pow_le_pow_left₀ h0 hu _
      _ ≤ _ := by norm_num
    rw [← mul_assoc,mul_right_comm,mul_right_comm _ _ (0.1:ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) i]

theorem small_tail {f : ℕ → ℝ} {Y : ℝ} (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) (h : HasSum (fun k => f (k+3)) Y)
    (hh : ∀ k, 3 ≤ k → f k ≤ 2*powerPair n t k) :
    Y ≤ 2*pair n t 1*(10*q^6) := by
  have hp := (exp_pos _).le.trans hq
  have h1 := (pair_pos b ht 1).le
  have hs := hasSum_geometric_of_lt_one (r := (0.1:ℝ)) (by norm_num) (by norm_num)
  rw [show 10*q^6=9*q^6*(1-0.1)⁻¹ by ring]
  refine hasSum_le ?_ h ((hs.mul_left _).mul_left _)
  intro i
  apply (hh _ (by omega)).trans
  have he := mul_le_mul_of_nonneg_left (pair_small b ht hq (i+3) (by omega))
    (sq_nonneg (↑(i+3:ℕ):ℝ))
  unfold powerPair
  linarith only [he,mul_le_mul_of_nonneg_left (tail_factor hp hu i) h1]
end
end HeatKernel.FirstFoot.Ensemble
