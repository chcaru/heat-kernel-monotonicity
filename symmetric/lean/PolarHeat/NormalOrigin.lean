/-
The radial Gauss identity forces the full first derivative of the metric to vanish at the center.
-/
import PolarHeat.PrincipalTransport

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

namespace Normalized
variable (h : Normalized g) (hr : ∀ᶠ y in 𝓝 (0:E), g y y = innerSL ℝ y)
include h hr

omit [FiniteDimensional ℝ E] in
lemma first_radial (v : E) : fderiv ℝ g 0 v v = 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hh := (((h.smooth.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by simp)).clm_apply (hasDerivAt_const (0:ℝ) v))
  have he : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using! hd.continuousAt.tendsto
  have hp : (fun t : ℝ => g (t • v) v) =ᶠ[𝓝 0] fun _ => innerSL ℝ v := by
    filter_upwards [he.eventually hr] with t ht
    by_cases hz : t = 0
    · simp [hz,h.origin]
    rw [map_smul,map_smul] at ht
    simpa only [inv_smul_smul₀ hz] using congrArg (fun L : E →L[ℝ] ℝ => t⁻¹ • L) ht
  simp only [map_zero,add_zero] at hh
  exact hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hp)

omit [FiniteDimensional ℝ E] in
lemma first_zero : fderiv ℝ g 0 = 0 := by
  let A := fderiv ℝ g 0
  have h₁ (v u w : E) : A v u w = A v w u := by
    have hd := h.smooth.differentiable (by simp) 0
    unfold A
    rw [← tensor_deriv hd,← tensor_deriv hd]
    congr 2
    exact funext fun x => (h.positive x).symm u w
  have h₂ (v u w : E) : A v u w = -A u v w := by
    have hh := h.first_radial hr (v+u)
    rw [map_add (fderiv ℝ g 0),_root_.add_apply,map_add,map_add,h.first_radial hr v,
      h.first_radial hr u,zero_add,add_zero] at hh
    exact congrArg (fun L : E →L[ℝ] ℝ => L w) (eq_neg_of_add_eq_zero_left hh)
  ext v u w
  change A v u w = 0
  linarith only [h₁ v u w,h₁ u v w,h₁ w u v,h₂ v u w,h₂ u w v,h₂ w v u]

end Normalized
end
end PolarHeat.Geometry
