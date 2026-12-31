/-
The complete second jet in normal coordinates from the symmetric pair, with no commuting restriction.
-/
import PolarHeat.PolarizedMetricHessian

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

include r

theorem mixed (u w v z : T) : metricHess g u w v z =
    -(1/3)*(⟪M.rho u v w,z⟫ + ⟪M.rho w v u,z⟫) := by
  have hh := cross r (u+w) v z
  have ha : metricHess g (u+w) (u+w) v z = metricHess g u u v z +
      metricHess g w u v z + (metricHess g u w v z + metricHess g w w v z) := by
    simp only [metricHess,map_add,_root_.add_apply]
  have he (y : T) : M.rho (u+w) v y = M.rho u v y + M.rho w v y := by
    have hb : M.rho v (u+w) y = M.rho v u y + M.rho v w y := (M.jac y v).map_add u w
    rw [M.rho_flip (u+w),M.rho_flip u,M.rho_flip w,hb,neg_add]
  rw [ha,exchange r w u,cross r u,cross r w,he,map_add,map_add] at hh
  simp only [inner_add_left] at hh
  linarith only [hh]

end NormalCurvature
end
end PolarHeat
