/-
Radial data required of a metric in normal coordinates. Only the second jet along each ray enters.
-/
import PolarHeat.JacobiFrameCurvature
import PolarHeat.SymbolsSmooth

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H)

open Geometry

structure Radial (g : T → Form T) : Prop where
  smooth : ContDiff ℝ ∞ g
  origin : g 0 = innerSL ℝ
  symm : ∀ x v w, g x v w = g x w v
  jet : ∀ v z, Jet (fun t => g (t • v) z z) (-(2/3)*⟪M.rho v z v,z⟫)

end NormalCurvature
end
end PolarHeat
