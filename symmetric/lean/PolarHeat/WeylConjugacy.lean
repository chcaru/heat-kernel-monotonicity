/-
Conjugation and exchange formulas for the ordinary root reflections.
-/
import PolarHeat.WeylAction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

theorem refl_square (a : V) : reflect a * reflect a = 1 :=
  LinearIsometryEquiv.ext (Mirror.invol _)

theorem refl_inv (a : V) : (reflect a)⁻¹ = reflect a :=
  inv_eq_of_mul_eq_one_right (refl_square a)

theorem refl_double (a : V) : reflect ((2:ℝ) • a) = reflect a := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [reflect_eq,reflect_eq,height_eq,height_eq,norm_smul,real_inner_smul_right,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),smul_smul]
  congr 2
  ring

theorem refl_conjugate (U : V ≃ₗᵢ[ℝ] V) (a : V) : reflect (U a) * U = U * reflect a := by
  apply LinearIsometryEquiv.ext
  intro v
  change reflect (U a) (U v) = U (reflect a v)
  rw [reflect_eq,reflect_eq,map_sub,map_smul,height_eq,height_eq,U.inner_map_map,U.norm_map]

theorem refl_exchange (a b : V) :
    reflect a * reflect b = reflect b * reflect (reflect b a) := by
  have h := refl_conjugate (reflect b) (reflect b a)
  rwa [show reflect b (reflect b a) = a from Mirror.invol _ _] at h

end
end PolarHeat.Harmonic
