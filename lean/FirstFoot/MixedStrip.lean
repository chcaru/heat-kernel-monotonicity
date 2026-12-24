/-
Remove the exponential's turn derivative before expanding the adjacent minor.
-/
import FirstFoot.MixedColumn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

def stripped (m σ : ℕ) (y t x : ℝ) (r : ℕ) :=
  det (head (pureColumn σ y t x r ∘ consecutive (m+1))
    (traceTable (m+1) (common m σ) t x))

theorem stripped_zero (m σ : ℕ) (y t x : ℝ) :
    stripped m σ y t x 0 = (bank m σ y 1).eval t x := by
  rw [bank,prepend_eval]
  rfl

theorem stripped_one (m σ : ℕ) (y t x : ℝ) :
    stripped m σ y t x 1 =
      (bank m σ y 2).tangent.eval t x - x*(bank m σ y 1).eval t x := by
  have he : traceRow (m+1) σ y t x 1 =
      pureColumn σ y t x 1 ∘ consecutive (m+1) + x • traceRow (m+1) σ y t x 0 := by
    funext i
    rw [Pi.add_apply,Pi.smul_apply,Function.comp_apply,traceRow,lower_column]
    rfl
  rw [bank,bank,skip,prepend_eval,prepend_eval,he,map_add,map_smul,smul_eq_mul,
    add_sub_cancel_right]
  rfl

theorem log_stripped (m r : ℕ) (y : ℝ) :
    Gaussian.Represents (fun σ s x => exp (-(y*x))*stripped m σ y (exp s) x r) := by
  let w := consecutive (m+1)
  have h (j : Fin (m+1)) := ((log_column r (w j) y).scale ((-1:ℝ)^j.val)).mul
    (log_common (w ∘ j.succAbove))
  have hh := Gaussian.Represents.sum univ _ h
  convert hh using 1
  funext σ s x
  rw [stripped,det,Matrix.det_succ_row_zero,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.of_apply,first,Function.comp_apply]
  change exp _ * (_ * _ * minorAt (w ∘ j.succAbove) (common m σ) (exp s) x) = _
  unfold w
  ring

end Mixed

end
end HeatKernel.FirstFoot
