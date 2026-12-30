/-
The squared differential on spherical exponential coordinates, split into the radial and normal parts.
-/
import PolarHeat.SphereDifferential

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

namespace Frames
variable (s : Frames E F)

open MatrixFlow

variable [FiniteDimensional ℝ E] [Nonempty (UnitVec F)]

def transverse (u : UnitVec F) (v : F) := v - ⟪u.val,v⟫ • u.val

omit [Nonempty (UnitVec F)] in
lemma orth (u : UnitVec F) (v : F) : ⟪u.val,transverse u v⟫ = 0 := by
  rw [transverse,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u.property]
  ring

lemma jacobi_length (x : UnitVec E) (u : UnitVec F) (v : F) (t : ℝ) :
    ‖fderiv ℝ (s.endpoint x) (t • u.val) v‖^2 =
      ⟪u.val,v⟫^2 + sinc t ^ 2 * ‖transverse u v‖^2 := by
  let z := transverse u v
  have he : v = ⟪u.val,v⟫ • u.val + z := (add_sub_cancel _ _).symm
  conv => lhs; rw [he,map_add,map_smul,s.radial,s.perp_deriv x t (orth u v)]
  have ha : ‖(-sin t) • x.val + cos t • s.up x u.val‖^2 = 1 := by
    simpa [velocity] using s.velocity_norm x u 1 t
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,s.perp,
    (s.up x).inner_map_map,orth]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ha,LinearIsometry.norm_map]
  ring
end Frames
end
end PolarHeat.Round
