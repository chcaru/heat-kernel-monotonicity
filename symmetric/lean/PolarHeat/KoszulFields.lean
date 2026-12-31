/-
Metric compatibility for differentiable representatives of vector fields.
-/
import PolarHeat.KoszulSymmetry

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem field_metric (hg : DifferentiableAt ℝ g x)
    (hp : ∀ᶠ y in 𝓝 x, Positive (g y)) {Y Z : E → E}
    (hy : DifferentiableAt ℝ Y x) (hz : DifferentiableAt ℝ Z x) (u : E) :
    fderiv ℝ (fun t => g t (Y t) (Z t)) x u =
      g x (fderiv ℝ Y x u + symbols g x u (Y x)) (Z x) +
      g x (Y x) (fderiv ℝ Z x u + symbols g x u (Z x)) := by
  have hd := (hg.hasFDerivAt.clm_apply hy.hasFDerivAt).clm_apply hz.hasFDerivAt
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_add,
    _root_.add_apply,symbols_metric hg hp]
  ring

end Geometry.Tensor
end
end PolarHeat
