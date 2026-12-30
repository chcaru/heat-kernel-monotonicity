/-
Normalized sphere polynomials by the three-term recurrence in the angle.
-/
import PolarHeat.SphereLevels

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

def zonal (s : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => cos
  | k+2 => fun t => ((2*((k:ℝ)+1)+s) * cos t * zonal s (k+1) t -
      ((k:ℝ)+1) * zonal s k t) / ((k:ℝ)+1+s)

@[simp] theorem first (s : ℝ) : zonal s 0 = fun _ => 1 := by rw [zonal]
@[simp] theorem linear (s : ℝ) : zonal s 1 = cos := by rw [zonal]

theorem quadratic (s t : ℝ) :
    zonal s 2 t = ((s+2) * cos t ^ 2 - 1) / (s+1) := by
  rw [zonal,linear,first]
  push_cast
  ring

theorem smooth (s : ℝ) (j : ℕ) : ContDiff ℝ ∞ (zonal s j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp only [first]; exact contDiff_const
  | one => simp only [linear]; exact contDiff_cos
  | more k h g => rw [zonal]; fun_prop

theorem pole (hs : 0 < s) (j : ℕ) : zonal s j 0 = 1 := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h g =>
    rw [zonal]
    dsimp only
    rw [cos_zero,h,g,div_eq_iff (by positivity)]
    ring

theorem antipodal (s : ℝ) (j : ℕ) (t : ℝ) : zonal s j (t+π) = (-1:ℝ)^j * zonal s j t := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h g =>
    rw [zonal]
    dsimp only
    rw [cos_add_pi,h,g,pow_succ,pow_succ]
    ring

end
end PolarHeat.ClassicalType.Spheres
