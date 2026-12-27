/-
The exact derivative of the radial determinant at the wall.
-/
import FirstFoot.RadialSine

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t y : ℝ}

def displaced (d : ℕ) (ht : 0 < t) (y h : ℝ) :=
  weighted d ht y h / denominator d y h

def onRay (d : ℕ) (ht : 0 < t) (y s : ℝ) := displaced d ht y (s-1)

theorem displaced_zero (d : ℕ) (ht : 0 < t) (y : ℝ) :
    displaced d ht y 0 = Mixed.profile (d+1) t y := by
  rw [displaced,weighted,adjust,joined_zero,denominator_zero,add_zero,one_mul]
  rfl

theorem onRay_one (d : ℕ) (ht : 0 < t) (y : ℝ) :
    onRay d ht y 1 = Mixed.profile (d+1) t y := by
  rw [onRay,sub_self,displaced_zero]

theorem displaced_rate (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    Rate (displaced d ht y)
      (displacement d y * SlopeLimit.spatialAt (d+1) t y) 0 := by
  have hn : denominator d y 0 ≠ 0 := by
    rw [denominator_zero]
    exact pow_ne_zero _ (Mixed.sine hy hu).ne'
  apply ((weighted_rate d ht hy hu).div (denominator_rate d hy hu) hn).congr
  rw [SlopeLimit.spatialAt,(Mixed.profile_deriv (Nat.succ_pos d) ht hy hu).deriv,mul_sub]

theorem radial_derivative (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (onRay d ht y)
      ((y - 1/((d+1:ℕ):ℝ)) * deriv (Mixed.profile (d+1) t) y) 1 := by
  have hd := displaced_rate d ht hy hu
  unfold Rate at hd
  rw [displaced_zero] at hd
  have hh := hd.comp_of_eq (1:ℝ) ((hasDerivAt_id' (1:ℝ)).sub_const 1) (sub_self (1:ℝ)).symm
  apply hh.congr_deriv
  rw [(SlopeLimit.profile_slope (Nat.succ_pos d) ht hy hu).deriv,
    displacement,Nat.cast_succ]
  ring

end Radial

end
end HeatKernel.FirstFoot
