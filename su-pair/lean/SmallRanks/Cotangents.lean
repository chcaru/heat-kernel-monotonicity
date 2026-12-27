/-
The key mixed sign on the angle triangle is the difference of two
reciprocal squared sines. Their ordering follows from a product identity.
-/
import SmallRanks.Denominators

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

def ratio (x : ℝ) := cos x / sin x
def strength (x : ℝ) := 1 / sin x ^ 2

def hor (x y : ℝ) := ratio x + (ratio (high x y) + ratio (low x y))/2
def ver (x y : ℝ) := 3 * (ratio (high x y) - ratio (low x y))/2

variable {x y : ℝ}

theorem ratio_diff (h : 0 < sin x) : HasDerivAt ratio (-strength x) x := by
  apply ((hasDerivAt_cos x).fun_div (hasDerivAt_sin x) h.ne').congr_deriv
  unfold strength
  rw [← neg_div]
  congr 1
  nlinarith [sin_sq_add_cos_sq x]

theorem ratio_smooth (h : 0 < sin x) : ContDiffAt ℝ 2 ratio x :=
  contDiff_cos.contDiffAt.div contDiff_sin.contDiffAt h.ne'

theorem strength_pos (h : 0 < sin x) : 0 < strength x :=
  one_div_pos.mpr (sq_pos_of_pos h)

theorem strength_order (h : inside x y) (hy : 0 ≤ y) :
    strength (high x y) ≤ strength (low x y) := by
  apply one_div_le_one_div_of_le (sq_pos_of_pos h.sl)
  have h1 : 0 ≤ sin (3*y) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [h.1,h.2,le_abs_self y])
  have he : sin x * sin (3*y) = sin (high x y)^2 - sin (low x y)^2 := by
    have hsum : high x y + low x y = x := by unfold high low;ring
    have hdif : high x y - low x y = 3*y := by unfold high low;ring
    have eq (p q : ℝ) : sin (p+q) * sin (p-q) = sin p^2 - sin q^2 := by
      rw [sin_add,sin_sub]
      linear_combination sin p^2 * sin_sq_add_cos_sq q - sin q^2 * sin_sq_add_cos_sq p
    simpa only [hsum,hdif] using eq (high x y) (low x y)
  exact sub_nonneg.mp (he ▸ mul_nonneg h.sx.le h1)

theorem high_x (x y : ℝ) : HasDerivAt (fun r => high r y) (1/2) x :=
  ((hasDerivAt_id' x).add_const (3*y)).div_const 2

theorem high_y (x y : ℝ) : HasDerivAt (high x) (3/2) y :=
  by unfold high; simpa using (((hasDerivAt_id' y).const_mul 3).const_add x).div_const 2

theorem low_x (x y : ℝ) : HasDerivAt (fun r => low r y) (1/2) x :=
  ((hasDerivAt_id' x).sub_const (3*y)).div_const 2

theorem low_y (x y : ℝ) : HasDerivAt (low x) (-3/2) y :=
  by unfold low; simpa using (((hasDerivAt_id' y).const_mul 3).const_sub x).div_const 2

end
end HeatKernel.FirstFoot.SmallRanks
