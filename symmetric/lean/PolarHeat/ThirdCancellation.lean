/-
The third derivatives of a coordinate change cancel under antisymmetrization of the first two slots.
-/
import PolarHeat.ConnectionPull

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem third (hs : ContDiffAt ℝ ∞ φ x) (u v w : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ φ) y v w) x ∧
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ φ) y v w) x u =
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ φ) y u w) x v := by
  have ht := hs.fderiv_right (m:=∞) (by simp)
  have hd := (ht.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hi := (ht.of_le (m:=2) (by decide)).isSymmSndFDerivAt (by simp)
  have a (v : E) := evaluated_deriv (evaluated_deriv hd v).differentiableAt w
  refine ⟨(a v).differentiableAt,?_⟩
  rw [(a v).fderiv,(a u).fderiv,(evaluated_deriv hd v).fderiv,(evaluated_deriv hd u).fderiv]
  exact DFunLike.congr_fun (hi u v) w

end Geometry.Tensor
end
end PolarHeat
