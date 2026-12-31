/-
Second derivative at the origin in the Jacobi factors, by differentiating t sinc(t) three times.
-/
import PolarHeat.MomentDivision

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

theorem sinc_second : HasDerivAt (deriv sinc) (-(1/3)) 0 := by
  obtain ⟨h,h'⟩ := contDiff_infty_iff_deriv.mp Stratum.sinc_smooth
  obtain ⟨h₁,h''⟩ := contDiff_infty_iff_deriv.mp h'
  have h₂ := (contDiff_infty_iff_deriv.mp h'').1
  have a : (fun x : ℝ => x * sinc x) = sin := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    rw [sinc_of_ne_zero hx,mul_div_cancel₀ _ hx]
  have b : (fun x : ℝ => sinc x + x * deriv sinc x) = cos := by
    funext x
    have H := (hasDerivAt_id' x).fun_mul (h x).hasDerivAt
    rw [a,one_mul] at H
    exact H.unique (hasDerivAt_sin x)
  have c : (fun x : ℝ => 2 * deriv sinc x + x * deriv (deriv sinc) x) =
      (fun x : ℝ => -sin x) := by
    funext x
    have H := (h x).hasDerivAt.fun_add ((hasDerivAt_id' x).fun_mul (h₁ x).hasDerivAt)
    rw [b] at H
    linarith only [H.unique (hasDerivAt_cos x)]
  have H := ((h₁ 0).hasDerivAt.const_mul 2).fun_add
    ((hasDerivAt_id' 0).fun_mul (h₂ 0).hasDerivAt)
  rw [c] at H
  have he := H.unique (hasDerivAt_sin 0).neg
  rw [cos_zero] at he
  have hd : -(1/3:ℝ) = deriv (deriv sinc) 0 := by linarith only [he]
  rw [hd]
  exact (h₁ 0).hasDerivAt

end NormalCurvature
end
end PolarHeat
