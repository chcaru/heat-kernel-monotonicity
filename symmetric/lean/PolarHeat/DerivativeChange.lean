/-
Derivative of the connection change law, retaining the third derivative before antisymmetrizing.
-/
import PolarHeat.PushedSymbols
import PolarHeat.VariableSymbols
import PolarHeat.ThirdCancellation

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable (hg : ContDiffAt ℝ ∞ g x)
    (hh : ∀ᶠ y in 𝓝 (φ x), ContDiffAt ℝ ∞ h y ∧ Positive (h y))
    (hs : ContDiffAt ℝ ∞ φ x)
    (r : ∀ᶠ y in 𝓝 x, Positive (g y) ∧ Pull g h φ y)
include hg hh hs r

set_option maxHeartbeats 650000 in
theorem derivative_change (u v w : E) :
    fderiv ℝ φ x (fderiv ℝ (fun y => symbols g y v w) x u) +
      fderiv ℝ (fderiv ℝ φ) x u (symbols g x v w) -
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ φ) y v w) x u =
    symbols h (φ x) (fderiv ℝ φ x v) (fderiv ℝ (fderiv ℝ φ) x u w) +
      (symbols h (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) (fderiv ℝ φ x w) +
        fderiv ℝ (fun a => symbols h a (fderiv ℝ φ x v) (fderiv ℝ φ x w)) (φ x)
          (fderiv ℝ φ x u)) := by
  have he : (fun y => fderiv ℝ φ y (symbols g y v w) -
      fderiv ℝ (fderiv ℝ φ) y v w) =ᶠ[𝓝 x]
      (fun y => symbols h (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)) := by
    filter_upwards [r] with y hy
    rw [change hy.1 hy.2,add_sub_cancel_right]
  obtain ⟨hf,ha⟩ := pushed hg r.self_of_nhds.1 hs u v w
  have hd := (hf.hasFDerivAt.fun_sub (third hs u v w).1.hasFDerivAt).fderiv
  rw [he.fderiv_eq] at hd
  rw [← variable_symbols hh hs,hd,← ha]
  rfl

end Geometry.Tensor
end
end PolarHeat
