/-
The nearest integer lift is separated by a uniform positive gap away from a tie.
-/
import FirstFoot.EndFast

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

def cost (v u : ℝ) := u^2-u*v
def gap (v u : ℝ) := 1-|v-2*u|

variable {j l : ℤ} {t y v : ℝ}

theorem gap_pos {u : ℝ} (h : |v-2*u| < 1) : 0 < gap v u :=
  sub_pos.mpr h

theorem separation (h : |v-2*(l+y)| < 1) (hj : j ≠ l) :
    gap v (l+y) ≤ cost v (j+y)-cost v (l+y) := by
  have he : (1:ℝ) ≤ |(j:ℝ)-l| := by
    have hi : (1:ℤ) ≤ |j-l| := by have := abs_pos.mpr (sub_ne_zero.mpr hj); omega
    exact_mod_cast hi
  let d := (j:ℝ)-l
  have hu := le_abs_self ((v-2*(l+y))*d)
  rw [abs_mul] at hu
  have hd := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ |d|-|v-2*(l+y)|)
  change (|d|-|v-2*(l+y)|)*1 ≤ (|d|-|v-2*(l+y)|) * |d| at hd
  rw [mul_one,sub_mul,← sq,sq_abs] at hd
  unfold cost gap
  linarith only [he,hu,hd]

def scaledAtom (σ k : ℕ) (l : ℤ) (y v t : ℝ) (j : ℤ) :=
  exp (t*cost v (l+y))*Gaussian.atom σ k j y t (v*t)

theorem scaled_expr (σ k : ℕ) (l : ℤ) (y v t : ℝ) (j : ℤ) :
    scaledAtom σ k l y v t j =
      wave σ j*(j+y)^k * exp (-t*(cost v (j+y)-cost v (l+y))) := by
  rw [scaledAtom,Gaussian.atom,mul_left_comm,← exp_add,cost,cost]
  congr 2
  ring

theorem scaled_sum (σ k : ℕ) (l : ℤ) (y v : ℝ) (ht : 0 < t) :
    HasSum (scaledAtom σ k l y v t) (exp (t*cost v (l+y))*moment σ k y t (v*t)) :=
  (atom_sum σ k y (v*t) ht).hasSum.mul_left _

theorem scaled_bound (σ k : ℕ) (h : |v-2*(l+y)| < 1) (ht : 1 ≤ t) (hj : j ≠ l) :
    ‖scaledAtom σ k l y v t j‖ ≤
      exp (-(t-1)*gap v (l+y))*‖scaledAtom σ k l y v 1 j‖ := by
  rw [scaled_expr,scaled_expr,norm_mul _ (exp _),norm_mul _ (exp _),Real.norm_eq_abs (exp _),
    Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),mul_left_comm (exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (separation h hj) (sub_nonneg.mpr ht)]

end Terminal

end
end HeatKernel.FirstFoot
