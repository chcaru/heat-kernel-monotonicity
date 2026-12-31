/-
A bounded linear functional commutes with a second spatial derivative.
-/
import PolarHeat.SmoothLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem second_read {U : E → V} {z : E} (hu : ContDiffAt ℝ 2 U z)
    (L : StrongDual ℝ V) (v w : E) :
    second (L ∘ U) z v w = L (fderiv ℝ (fderiv ℝ U) z v w) := by
  let B := ContinuousLinearMap.compL ℝ E V ℝ L
  have he : fderiv ℝ (L ∘ U) =ᶠ[𝓝 z] B ∘ fderiv ℝ U := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    rw [fderiv_comp _ L.differentiableAt (hy.differentiableAt (by norm_num)),L.fderiv]
    rfl
  have hd := (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [second,he.fderiv_eq,fderiv_comp _ B.differentiableAt hd,B.fderiv]
  rfl

end
end PolarHeat.Riemann.Diffusion
