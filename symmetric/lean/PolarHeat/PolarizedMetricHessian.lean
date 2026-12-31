/-
Polarization in the two metric slots, valid for all vectors, including mixed or zero root directions.
-/
import PolarHeat.MetricHessianSymmetry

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

theorem repeated (u v : T) :
    metricHess g u u v v = -(2/3)*⟪M.rho u v u,v⟫ :=
  (twice r.smooth u v v).unique (r.jet u v).2.2

theorem cross (u v z : T) : metricHess g u u v z = -(2/3)*⟪M.rho u v u,z⟫ := by
  have hm := derivative r u u (v+z) (v+z)
  simp only [map_add,_root_.add_apply] at hm
  have hh := hm.unique (((derivative r u u v v).fun_add (derivative r u u z v)).fun_add
    ((derivative r u u v z).fun_add (derivative r u u z z)))
  rw [repeated r,repeated r,repeated r,swap r u u z v] at hh
  have he : M.rho u (v+z) u = M.rho u v u + M.rho u z u := (M.jac u u).map_add v z
  rw [he,inner_add_left,inner_add_right,inner_add_right,M.rho_symm u z u v] at hh
  linarith only [hh]

end NormalCurvature
end
end PolarHeat
