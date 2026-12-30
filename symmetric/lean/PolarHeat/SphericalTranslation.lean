/-
The transverse component of a translated infinitesimal motion is multiplied by the cosine of the angle.
-/
import PolarHeat.AdjointRotation
import PolarHeat.OrbitDifferential
import PolarHeat.TripleCurvature

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

/-- A radius r sphere has Jacobi eigenvalue one transverse to every
velocity of length r. Only this curvature identity will be needed in
the development of the spherical cosine rule. -/
structure Spherical (D : Submodule ℝ T) (r : ℝ) : Prop where
  pos : 0 < r
  transverse : ∀ a ∈ D, ‖a‖ = r → ∀ b ∈ D, ⟪a,b⟫ = 0 → M.jac a a b = b

variable {M} (g : M.Spherical D r)
include g

theorem Spherical.tangent (hv : v ∈ D) (hn : ‖v‖ = r) (hw : w ∈ D)
    (ho : ⟪v,w⟫ = 0) :
    ⁅M.P v,⁅M.P v,M.P w⁆⁆ = -M.P w := by
  rw [Bracket.flip,← M.P_jac,g.transverse v hv hn w hw ho]

theorem Spherical.translate (hv : v ∈ D) (hn : ‖v‖ = r) (hw : w ∈ D)
    (ho : ⟪v,w⟫ = 0) (t : ℝ) :
    M.P w (M.point (t • v)) = cos t • M.travel (t • v) (M.P w M.o) := by
  have hb : ⁅M.P v,M.P w⁆ = (1:ℝ) • ⁅M.P v,M.P w⁆ := (one_smul ..).symm
  have hc := g.tangent hv hn hw ho
  have he := plane hb (by rwa [one_smul]) (-t)
  rw [neg_neg,neg_mul,mul_one,cos_neg,← M.inverse_flow (M.mem v) t,← M.travel_smul] at he
  have hu := DFunLike.congr_fun he M.o
  rw [mul_apply_eq_comp,mul_apply_eq_comp,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,(M.bracket_mem v w).2,smul_zero,add_zero] at hu
  have hi := congrArg (M.travel (t • v)) hu
  rw [← mul_apply_eq_comp (M.travel (t • v)) (star (M.travel (t • v))),
    (M.unitary (M.travel_mem _)).1,map_smul] at hi
  exact hi

end SymmetricPair
end
end PolarHeat
