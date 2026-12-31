/-
Differentiating the image of a connection coefficient including the derivative of the chart differential.
-/
import PolarHeat.SymbolsSmooth

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem pushed (hg : ContDiffAt ℝ ∞ g x) (p : Positive (g x))
    (hs : ContDiffAt ℝ ∞ φ x) (u v w : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ φ y (symbols g y v w)) x ∧
    fderiv ℝ (fun y => fderiv ℝ φ y (symbols g y v w)) x u =
      fderiv ℝ φ x (fderiv ℝ (fun y => symbols g y v w) x u) +
        fderiv ℝ (fderiv ℝ φ) x u (symbols g x v w) := by
  have hd := (hs.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hc : ContDiffAt ℝ ∞ (fun y => symbols g y v w) x :=
    smooth_symbols (p:=id) (v:=fun _ => v) (w:=fun _ => w) hg p
      contDiffAt_id contDiffAt_const contDiffAt_const
  have ht := hd.hasFDerivAt.clm_apply (hc.differentiableAt (by simp)).hasFDerivAt
  refine ⟨ht.differentiableAt,?_⟩
  rw [ht.fderiv]
  rfl

end Geometry.Tensor
end
end PolarHeat
