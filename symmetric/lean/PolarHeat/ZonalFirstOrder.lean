/-
Raising and lowering identities for the normalized angular functions.
-/
import PolarHeat.ZonalDerivative

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

set_option maxHeartbeats 600000 in
theorem derivative_pair (hs : 0 < s) (k : ℕ) (t : ℝ) :
    sin t * deriv (zonal s k) t = ((k:ℝ)+s) * (zonal s (k+1) t - cos t * zonal s k t) ∧
    sin t * deriv (zonal s (k+1)) t = ((k:ℝ)+1) * (cos t * zonal s (k+1) t - zonal s k t) := by
  induction k with
  | zero =>
    rw [first,linear,deriv_const,Real.deriv_cos]
    constructor
    · simp
    push_cast
    linear_combination -sin_sq_add_cos_sq t
  | succ k ih =>
    obtain ⟨a,b⟩ := ih
    push_cast
    constructor
    · linear_combination b - recurrence hs k t
    apply mul_left_cancel₀ (show (k:ℝ)+1+s ≠ 0 by positivity)
    linear_combination sin t * recurrence' hs k t +
      (2*((k:ℝ)+1)+s) * cos t * b - ((k:ℝ)+1) * a -
      ((k:ℝ)+2)*cos t*recurrence hs k t -
      (2*((k:ℝ)+1)+s) * zonal s (k+1) t * sin_sq_add_cos_sq t

end
end PolarHeat.ClassicalType.Spheres
