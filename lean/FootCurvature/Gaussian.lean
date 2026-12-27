/-
Tilted Gaussian rows and a time-independent summable bound
after the constant mode has been removed.
-/
import FootCurvature.Extraction

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

variable {v y t : ℝ} {σ k r : ℕ}

def row (σ : ℕ) (y v : ℝ) (r k : ℕ) (t x : ℝ) :=
  exp (t*cost v y-y*x) * (t⁻¹)^r * pureColumn σ y t (v*t+x) r k

theorem atom_identity (σ k : ℕ) (y v t x : ℝ) (j : ℤ) :
    stretch x (scaledAtom σ k 0 y v t) j =
      exp (t*cost v y-y*x) * Gaussian.atom σ k j y t (v*t+x) := by
  simp only [stretch,scaledAtom,Gaussian.atom,Int.cast_zero,zero_add]
  rw [mul_left_comm (exp (t*cost v y)),mul_left_comm (exp _),mul_left_comm (exp (t*cost v y-y*x)),
    ← exp_add,← exp_add,← exp_add]
  congr 2
  ring

theorem row_expansion (σ k : ℕ) (y v : ℝ) (ht : 0 < t) (x : ℝ) :
    HasSum (stretch x (scaledAtom σ k 0 y v t)) (row σ y v 0 k t x) := by
  rw [row,pureColumn,pow_zero,mul_one]
  exact ((atom_sum σ k y (v*t+x) ht).hasSum.mul_left _).congr_fun
    fun j => atom_identity σ k y v t x j

theorem row_rapid (σ k : ℕ) (y v : ℝ) (ht : 0 < t) :
    Rapid (scaledAtom σ k 0 y v t) := fun x => (row_expansion σ k y v ht x).summable

def tail (σ k : ℕ) (y v t : ℝ) : Coeff :=
  exp ((1-v)*t) • (scaledAtom σ k 0 y v t - spike (y^k))

theorem tail_rapid (σ k : ℕ) (y v : ℝ) (ht : 0 < t) : Rapid (tail σ k y v t) :=
  rapid_smul (rapid_sub (row_rapid σ k y v ht) (spike_rapid _)) _

theorem tail_identity (σ k : ℕ) (y v : ℝ) (ht : 0 < t) (x : ℝ) :
    row σ y v 0 k t x = y^k + factor (1-v) 0 t * Wronskians.value 0 (tail σ k y v t) x := by
  rw [tail,value_scale,Wronskians.value,series_sub (row_rapid σ k y v ht) (spike_rapid _),
    series_real,series_real,sub_zero,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,
    totalSum,totalSum,(row_expansion σ k y v ht x).tsum_eq,(spike_sum _ _).tsum_eq,
    factor,pow_zero,one_mul,← mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul,
    add_sub_cancel]

theorem gap_lower (hv' : v < 1) (hy : 0 ≤ y) (hu : y < v) :
    1-v ≤ Terminal.gap v ((0:ℤ)+y) ∧ |v-2*((0:ℤ)+y)| < 1 := by
  simp only [Terminal.gap,Int.cast_zero,zero_add]
  have h : |v-2*y| ≤ v := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨by linarith,h.trans_lt hv'⟩

theorem tail_bound (σ k : ℕ) (hv' : v < 1) (hy : 0 ≤ y)
    (hu : y < v) (ht : 1 ≤ t) (j : ℤ) :
    |tail σ k y v t j| ≤ exp (1-v) * ‖scaledAtom σ k 0 y v 1 j‖ := by
  by_cases hj : j = 0
  · subst j
    simp only [tail,Pi.smul_apply,Pi.sub_apply,spike,if_true,scaled_expr,wave,Int.natAbs_zero,
      mul_zero,pow_zero,Int.cast_zero,zero_add,one_mul,sub_self,exp_zero,mul_one,
      smul_eq_mul,abs_zero]
    positivity
  have hh := gap_lower hv' hy hu
  simp only [tail,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,spike,if_neg hj,sub_zero,
    abs_mul,abs_of_pos (exp_pos _),← Real.norm_eq_abs (scaledAtom σ k 0 y v t j)]
  refine (mul_le_mul_of_nonneg_left (scaled_bound σ k hh.2 ht hj) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr ht)])) (norm_nonneg _)

end
end HeatKernel.FirstFoot.FootCurvature
