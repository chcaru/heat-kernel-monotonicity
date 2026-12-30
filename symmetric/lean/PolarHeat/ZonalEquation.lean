/-
The sphere radial eigenvalue equation at every nonsingular angle, in all degrees.
-/
import PolarHeat.ZonalFirstOrder

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

theorem derivative_pair' (hs : 0 < s) (k : ℕ) (t : ℝ) :
    cos t * deriv (zonal s (k+1)) t + sin t * deriv (deriv (zonal s (k+1))) t =
      ((k:ℝ)+1) * (-sin t * zonal s (k+1) t +
        cos t * deriv (zonal s (k+1)) t - deriv (zonal s k) t) := by
  have h₂ : ContDiff ℝ (1+1) (zonal s (k+1)) := contDiff_infty.mp (smooth s (k+1)) 2
  have hd := h₂.deriv'.differentiable one_ne_zero t
  have a := (hasDerivAt_sin t).mul hd.hasDerivAt
  have b := (((hasDerivAt_cos t).mul (diff s (k+1) t)).sub (diff s k t)).const_mul ((k:ℝ)+1)
  exact a.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun x => (derivative_pair hs k x).2))

set_option maxHeartbeats 600000 in
theorem equation (hs : 0 < s) (j : ℕ) (ht : sin t ≠ 0) :
    deriv (deriv (zonal s j)) t + s * cot t * deriv (zonal s j) t =
      -eigen s j * zonal s j t := by
  cases j with
  | zero => simp [eigen]
  | succ k =>
    obtain ⟨a,b⟩ := derivative_pair hs k t
    rw [cot_eq_cos_div_sin,eigen]
    push_cast
    field_simp
    apply mul_left_cancel₀ ht
    linear_combination sin t * derivative_pair' hs k t + ((k:ℝ)+s)*cos t*b -
      ((k:ℝ)+1)*a + ((k:ℝ)+1)*((k:ℝ)+s)*zonal s (k+1) t * sin_sq_add_cos_sq t

end
end PolarHeat.ClassicalType.Spheres
