/-
A uniform error bound for the reversed coefficients of the Laguerre polynomial.
-/
import ClassicalGroups.AnalyticTail

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def gapCoeff (a b j : ℕ) := (a.descFactorial j:ℝ) * b.descFactorial j / ((a:ℝ)^2)^j

variable {a b : ℕ}

theorem coeff_zero (a b : ℕ) : gapCoeff a b 0 = 1 := by simp [gapCoeff]

theorem coeff_bounds (j : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    0 ≤ gapCoeff a b j ∧ gapCoeff a b j ≤ 1 := by
  unfold gapCoeff
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have e : a.descFactorial j * b.descFactorial j ≤ (a^2)^j := by
    rw [sq,mul_pow]
    exact Nat.mul_le_mul (Nat.descFactorial_le_pow a j)
      ((Nat.descFactorial_le_pow b j).trans (Nat.pow_le_pow_left hb j))
  exact_mod_cast e

theorem coeff_succ (a b j : ℕ) :
    gapCoeff a b (j+1) = gapCoeff a b j *
      ((((a-j:ℕ):ℝ)*↑(b-j:ℕ)) / (a:ℝ)^2) := by
  unfold gapCoeff
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,pow_succ,
    div_mul_div_comm]
  ring

theorem coeff_error (j : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    (1 - gapCoeff a b j)*a ≤ ((a:ℝ)-b+1)*(j:ℝ)^2 := by
  induction j with
  | zero => simp [coeff_zero]
  | succ j ih =>
    have h : 0 < (a:ℝ) := by positivity
    have h' : (b:ℝ) ≤ a := by exact_mod_cast hb
    have h1 : (a:ℝ)-j ≤ ↑(a-j:ℕ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (show a ≤ a-j+j by omega)
    have h2 : (b:ℝ)-j ≤ ↑(b-j:ℕ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (show b ≤ b-j+j by omega)
    have h3 : ((((a-j:ℕ):ℝ)*↑(b-j:ℕ)) / (a:ℝ)^2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (show (a-j)*(b-j) ≤ a^2 by rw [sq];exact Nat.mul_le_mul (by omega) (by omega))
    have h4 : (1 - ((((a-j:ℕ):ℝ)*↑(b-j:ℕ)) / (a:ℝ)^2))*a ≤ a - (b:ℝ) + 2*j := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ ↑(b-j:ℕ)),
        mul_le_mul_of_nonneg_left h2 h.le,show ((b-j:ℕ):ℝ) ≤ a by exact_mod_cast
          (show b-j ≤ a by omega)]
    rw [coeff_succ,Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coeff_bounds j ha hb).2 (sub_nonneg.mpr h3)) h.le
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (by positivity : (0:ℝ) ≤ j)]
end
end HeatKernel.FirstFoot.ShortTime
