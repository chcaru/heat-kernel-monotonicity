/-
The quadratic Hessian contraction equals the Christoffel correction on the diagonal, hence gives every orthonormal trace.
-/
import PolarHeat.HessianChange
import PolarHeat.ChristoffelMap

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {ι : Type} [Fintype ι] {a : ι → E}

theorem hess_diagonal (p : Positive (g x)) (r : Resolves (g x) a) (f : E → ℝ) (u : E) :
    hess g a f x u u = second f x u u - fderiv ℝ f x (symbols g x u u) := by
  rw [hess_apply,← r.grad (fderiv ℝ f x) (symbols g x u u),p.symm _ (symbols g x u u),identity p,gamma_apply]
  ring

end Geometry.Tensor
end
end PolarHeat
