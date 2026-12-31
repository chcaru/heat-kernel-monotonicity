/-
The linear term in the Christoffel symbols in the symmetric-space normal chart.
-/
import PolarHeat.ChristoffelDerivative
import PolarHeat.MixedMetricHessian

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H}

open Geometry

variable {g : T → Form T} (r : Radial M g)

variable [FiniteDimensional ℝ T]

open Tensor

include r

theorem symbol_jet (u v w z : T) :
    ⟪fderiv ℝ (fun x => symbols g x v w) 0 u,z⟫ =
      -(1/3)*(⟪M.rho u v w,z⟫ + ⟪M.rho u w v,z⟫) := by
  rw [christoffel r,mixed r,mixed r,mixed r,M.rho_symm z v u w,
    M.rho_flip w v,inner_neg_left]
  have h := M.rho_skew u v z w
  have k := M.rho_skew u w z v
  rw [real_inner_comm] at h k
  linarith only [h,k]

end NormalCurvature
end
end PolarHeat
