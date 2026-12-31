/-
Product rule for the pullback of the Christoffel symbols by a variable frame.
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

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1500000

omit [FiniteDimensional ℝ E] in
theorem variable_symbols (hh : ∀ᶠ y in 𝓝 (φ x), ContDiffAt ℝ ∞ h y ∧ Positive (h y))
    (hs : ContDiffAt ℝ ∞ φ x) (u v w : E) :
    fderiv ℝ (fun y => symbols h (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)) x u =
      symbols h (φ x) (fderiv ℝ φ x v) (fderiv ℝ (fderiv ℝ φ) x u w) +
      (symbols h (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) (fderiv ℝ φ x w) +
        fderiv ℝ (fun a => symbols h a (fderiv ℝ φ x v) (fderiv ℝ φ x w)) (φ x)
          (fderiv ℝ φ x u)) := by
  have hc := (coefficients_smooth hh).differentiableAt (by simp)
  have hd := (hs.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have ha := HasFDerivAt.comp (𝕜 := ℝ) (f:=φ) (G:=F →L[ℝ] F →L[ℝ] F)
    (g := coefficients h) x hc.hasFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt
  have ht := (ha.clm_apply (evaluated_deriv hd v)).clm_apply (evaluated_deriv hd w)
  have hb := evaluated_deriv hc (fderiv ℝ φ x v)
  have hz := evaluated_deriv hb.differentiableAt (fderiv ℝ φ x w)
  simp only [Function.comp_def,coefficients_apply] at ht hz hb
  rw [ht.fderiv,hz.fderiv,hb.fderiv]
  rfl

end Geometry.Tensor
end
end PolarHeat
