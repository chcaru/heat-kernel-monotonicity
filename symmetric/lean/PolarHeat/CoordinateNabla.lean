/-
Differentiate a covariant derivative along a variable vector field.
-/
import PolarHeat.SmoothCoefficients

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {U V W : E → E}

def nabla (g : E → Form E) (V W : E → E) (x : E) : E :=
  fderiv ℝ W x (V x) + coefficients g x (V x) (W x)

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000 in
theorem nabla_derivative (r : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ Positive (g y))
    (hv : DifferentiableAt ℝ V x) (hw : ContDiffAt ℝ 2 W x) :
    DifferentiableAt ℝ (nabla g V W) x ∧ ∀ u : E,
      fderiv ℝ (nabla g V W) x u =
        fderiv ℝ W x (fderiv ℝ V x u) + fderiv ℝ (fderiv ℝ W) x u (V x) +
        (coefficients g x (V x) (fderiv ℝ W x u) +
          (coefficients g x (fderiv ℝ V x u) (W x) +
            fderiv ℝ (fun y => symbols g y (V x) (W x)) x u)) := by
  have hc := (coefficients_smooth r).differentiableAt (by simp)
  have hd := (hw.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have ha := hd.hasFDerivAt.clm_apply hv.hasFDerivAt
  have ht := (hc.hasFDerivAt.clm_apply hv.hasFDerivAt).clm_apply (hw.differentiableAt (by decide)).hasFDerivAt
  have hm := ha.fun_add ht
  refine ⟨hm.differentiableAt,?_⟩
  have hb := evaluated_deriv hc (V x)
  have hz := evaluated_deriv hb.differentiableAt (W x)
  intro u
  simp only [coefficients_apply] at hz hb
  unfold nabla
  rw [hm.fderiv,hz.fderiv,hb.fderiv]
  rfl

end Geometry.Tensor
end
end PolarHeat
