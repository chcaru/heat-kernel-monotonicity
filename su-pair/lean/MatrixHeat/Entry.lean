/-
Separate the inverse-time polynomial and the Gaussian cost of an
integer from a fixed summable bound for each confluent column entry.
-/
import MatrixHeat.Center

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Lattice

variable {n : ℕ} {u : Vec n} {t : ℝ}

def envelope : ℕ → ℕ → ℤ → ℝ
  | 0, k, j => |Lattice.entry 1 j 0 k|
  | r+1, k, j => k * envelope r (k-1) j + 2 * envelope r (k+1) j

theorem envelope_nonneg (r k : ℕ) (j : ℤ) : 0 ≤ envelope r k j := by
  induction r generalizing k with
  | zero => exact abs_nonneg _
  | succ r ih =>
    rw [envelope]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _)) (mul_nonneg zero_le_two (ih _))

theorem envelope_sum (r k : ℕ) : Summable (envelope r k) := by
  induction r generalizing k with
  | zero =>
    refine (unweighted 0 k zero_lt_one 0).summable.abs.congr fun j => ?_
    rw [add_zero,envelope]
  | succ r ih =>
    exact ((ih (k-1)).mul_left (k:ℝ)).add ((ih (k+1)).mul_left 2)

theorem entry_bound {T : ℝ} (ht : 1 ≤ T) (r k : ℕ) (j : ℤ) :
    |Lattice.entry T j r k| ≤ T^r * exp ((1-T)*(j:ℝ)^2) * envelope r k j := by
  have ht' : 0 < T := zero_lt_one.trans_le ht
  induction r generalizing k with
  | zero =>
    simp only [Lattice.entry,envelope,abs_mul,abs_of_pos (exp_pos _),pow_zero,one_mul]
    rw [mul_left_comm,← exp_add]
    exact le_of_eq (by ring_nf)
  | succ r ih =>
    rw [entry_step,envelope]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos (show 0 < 2*T by positivity)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (k-1)) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (ih (k+1)) (by positivity))).trans ?_
    rw [mul_add]
    apply add_le_add
    · have hm := pow_le_pow_right₀ ht (Nat.le_succ r)
      rw [mul_left_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
        (mul_nonneg (Nat.cast_nonneg _) (envelope_nonneg _ _ _))
    · exact le_of_eq (by rw [pow_succ]; ring)

end
end HeatKernel.FirstFoot.MatrixHeat
