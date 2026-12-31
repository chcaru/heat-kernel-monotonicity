/-
Compute the Levi-Civita curvature in exponential coordinates. The sign agrees with the nonnegative Jacobi operator convention.
-/
import PolarHeat.NormalSymbols

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The curvature in coordinates. We use R(u,v)w = [∇ᵤ,∇ᵥ]w for constant fields. -/
def curvature (g : T → Form T) (x u v w : T) : T :=
  fderiv ℝ (fun y => symbols g y v w) x u - fderiv ℝ (fun y => symbols g y u w) x v +
    symbols g x u (symbols g x v w) - symbols g x v (symbols g x u w)

end Geometry.Tensor

namespace NormalCurvature

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H}

open Geometry

variable {g : T → Form T} (r : Radial M g)

variable [FiniteDimensional ℝ T]

open Tensor

include r

theorem triple (u v w : T) : curvature g 0 u v w = -M.rho u v w := by
  apply ext_inner_right ℝ
  intro z
  rw [curvature,symbols_zero r,symbols_zero r,add_zero,sub_zero,inner_sub_left,
    symbol_jet r,symbol_jet r,M.rho_flip v u,inner_neg_left]
  have h := M.rho_bianchi u v w z
  rw [M.rho_flip w u,inner_neg_left] at h
  linarith only [h]

theorem jacobi (u v w : T) : curvature g 0 w v u = M.jac u v w := by
  rw [triple r,M.rho_flip w v,neg_neg]
  rfl

end NormalCurvature
end
end PolarHeat
