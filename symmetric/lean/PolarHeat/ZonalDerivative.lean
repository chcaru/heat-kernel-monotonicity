/-
Derivative of the normalized three-term recurrence.
-/
import PolarHeat.ZonalRecurrence

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

theorem diff (s : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (zonal s j) (deriv (zonal s j) t) t :=
  ((smooth s j).differentiable (by simp) t).hasDerivAt

theorem recurrence (hs : 0 < s) (k : ℕ) (t : ℝ) :
    ((k:ℝ)+1+s) * zonal s (k+2) t = (2*((k:ℝ)+1)+s) * cos t * zonal s (k+1) t -
      ((k:ℝ)+1) * zonal s k t := by
  rw [zonal]
  dsimp only
  rw [mul_div_cancel₀ _ (by positivity)]

theorem recurrence' (hs : 0 < s) (k : ℕ) (t : ℝ) :
    ((k:ℝ)+1+s) * deriv (zonal s (k+2)) t = (2*((k:ℝ)+1)+s) *
      (-sin t * zonal s (k+1) t + cos t * deriv (zonal s (k+1)) t) -
      ((k:ℝ)+1) * deriv (zonal s k) t := by
  have a := (diff s (k+2) t).const_mul ((k:ℝ)+1+s)
  have b := (((hasDerivAt_cos t).mul (diff s (k+1) t)).const_mul (2*((k:ℝ)+1)+s)).sub
    ((diff s k t).const_mul ((k:ℝ)+1))
  refine a.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
  exact (recurrence hs k x).trans (by dsimp;ring)

end
end PolarHeat.ClassicalType.Spheres
