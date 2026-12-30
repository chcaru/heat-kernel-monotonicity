/-
The mixed Jacobi operators of a flat pairwise commute and satisfy a rank-one exchange identity.
-/
import PolarHeat.JacobiPositivity

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem jac_exchange {z : T} (hc : Commute (M.P w) (M.P z)) (v u : T) :
    M.jac v w * M.jac z u = M.jac v z * M.jac w u := by
  ext y
  apply M.inj
  simp only [Module.End.mul_apply,M.P_jac]
  rw [Bracket.flip (M.P w) ⁅⁅M.P u,M.P y⁆,M.P z⁆,
    Bracket.flip (M.P z) ⁅⁅M.P u,M.P y⁆,M.P w⁆,Bracket.commute hc]

theorem jac_commute {z u : T} (hwz : Commute (M.P w) (M.P z))
    (hvz : Commute (M.P v) (M.P z)) (hwu : Commute (M.P w) (M.P u))
    (hvu : Commute (M.P v) (M.P u)) : Commute (M.jac v w) (M.jac z u) := by
  rw [commute_iff_eq,M.jac_exchange hwz,M.jac_flip hvz,M.jac_flip hwu,M.jac_exchange hvu]

theorem jac_smul_right (v w z : T) (t : ℝ) :
    M.jac v (t • w) z = t • M.jac v w z := by
  apply M.inj
  rw [M.P_jac,map_smul,Bracket.smul_left,Bracket.smul_left,map_smul,M.P_jac]

theorem jac_add_right (v w u z : T) :
    M.jac v (w+u) z = M.jac v w z + M.jac v u z := by
  apply M.inj
  rw [M.P_jac,map_add,Bracket.add_left,Bracket.add_left,map_add,M.P_jac,M.P_jac]

/-- Pairwise commuting infinitesimal translations. -/
def Abelian (F : Submodule ℝ T) : Prop :=
  ∀ v ∈ F, ∀ w ∈ F, Commute (M.P v) (M.P w)

/-- A maximal abelian subspace of tangent translations. -/
structure Flat (F : Submodule ℝ T) : Prop where
  abelian : M.Abelian F
  central : ∀ v, (∀ w ∈ F, Commute (M.P v) (M.P w)) → v ∈ F

end SymmetricPair
end
end PolarHeat
