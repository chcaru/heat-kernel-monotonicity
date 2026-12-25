/-
Normalize every winding coefficient and compare its logarithmic turn derivatives.
-/
import FirstFoot.SlopeError

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y : ℝ}

/-- Scalar-independent notation for the normalized edge profile. -/
def edge (m : ℕ) (t y : ℝ) (j : ℤ) :=
  exp (t * (j+y)^2 / (m+1)) * Edge.coeff m t y j / sin (π*y)^m

def angular (m : ℕ) (y : ℝ) (j : ℤ) (t : ℝ) :=
  deriv (fun z => log (edge m t z j)) y

theorem edge_pos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) :
    0 < edge m t y j := div_pos (mul_pos (exp_pos _) (Edge.coeff_pos hm ht hy hu _))
      (pow_pos (Mixed.sine hy hu) _)

theorem differential (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) :
    HasDerivAt (fun u => log (edge m t u j)) (adjusted m t y j - offset m y) y := by
  have hd := ((((hasDerivAt_id' y).const_add (j:ℝ)).pow 2).const_mul t).div_const (m+1:ℝ)
  have he := level_deriv hm ht hy hu j
  have hs := (((hasDerivAt_id' y).const_mul π).sin.log (Mixed.sine hy hu).ne').const_mul (m:ℝ)
  refine (((hd.fun_add he).fun_sub hs).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with z h0 h1
    have ha := (Edge.coeff_pos hm ht h0 h1 j).ne'
    rw [edge,Real.log_div (mul_ne_zero (exp_pos _).ne' ha)
        (pow_ne_zero _ (Mixed.sine h0 h1).ne'),Real.log_mul (exp_pos _).ne' ha,
        Real.log_exp,Real.log_pow,Pi.pow_apply]
  · norm_num [adjusted,offset,step]
    ring

theorem angular_eq (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) :
    angular m y j t = adjusted m t y j - offset m y :=
  (differential hm ht hy hu j).deriv

theorem coefficient_spread (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (i j : ℤ) :
    |angular m y j t - angular m y i t| ≤
      (m:ℝ)*step (m+1) t*factor (m+1) t := by
  rw [angular_eq hm ht hy hu,angular_eq hm ht hy hu,sub_sub_sub_cancel_right]
  exact abs_sub_le_iff.mpr ⟨oscillation hm ht hy hu i j,oscillation hm ht hy hu j i⟩

theorem angular_one (m : ℕ) :
    angular m (foot (m+1)) 1 = Mixed.spatial m := by
  funext t
  simp only [angular,edge,Int.cast_one,Mixed.spatial,Mixed.profile]

end SlopeLimit

end
end HeatKernel.FirstFoot
