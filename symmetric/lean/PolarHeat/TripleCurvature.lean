/-
Derive curvature symmetries and the Bianchi identity for the tangent Lie triple system.
-/
import PolarHeat.CommutatorCalculus
import PolarHeat.IsotropyBracket

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

def rho (v w : T) := M.ad ⁅M.P v,M.P w⁆

theorem P_rho (v w z : T) : M.P (M.rho v w z) = ⁅⁅M.P v,M.P w⁆,M.P z⁆ :=
  M.P_ad (M.bracket_mem v w) z

theorem cyclic (v w z : T) :
    M.rho v w z + M.rho w z v + M.rho z v w = 0 := by
  apply M.inj
  simp only [map_add,map_zero,M.P_rho,Bracket.cyclic]

theorem rho_flip (v w z : T) : M.rho v w z = -M.rho w v z := by
  apply M.inj
  rw [map_neg,M.P_rho,M.P_rho,Bracket.flip (M.P v),Bracket.neg_left]

theorem rho_skew (v w z u : T) :
    ⟪z,M.rho v w u⟫ + ⟪M.rho v w z,u⟫ = 0 :=
  M.ad_skew (M.bracket_mem v w) z u

theorem rho_bianchi (v w z u : T) :
    ⟪M.rho v w z,u⟫ + ⟪M.rho w z v,u⟫ + ⟪M.rho z v w,u⟫ = 0 := by
  rw [← inner_add_left,← inner_add_left,M.cyclic,inner_zero_left]

theorem rho_symm (v w z u : T) :
    ⟪M.rho v w z,u⟫ = ⟪M.rho z u v,w⟫ := by
  have hs (a b c d : T) : ⟪M.rho a b c,d⟫ = -⟪M.rho a b d,c⟫ := by
    rw [real_inner_comm d]
    exact eq_neg_of_add_eq_zero_left (M.rho_skew a b d c)
  have ht (a b c d : T) : ⟪M.rho a b c,d⟫ = -⟪M.rho b a c,d⟫ := by
    rw [M.rho_flip a b,inner_neg_left]
  have h₁ := M.rho_bianchi v w z u
  have h₂ := M.rho_bianchi v w u z
  have h₃ := M.rho_bianchi v z u w
  have h₄ := M.rho_bianchi w z u v
  rw [hs v w u] at h₂
  rw [ht v z,hs z v u,hs u v z] at h₃
  rw [hs w z u,hs z u w,ht u w,hs w u z] at h₄
  linarith only [h₁,h₂,h₃,h₄]

/-- Signed so that the compact-type Jacobi operator is nonnegative. -/
def jac (v w : T) : T →ₗ[ℝ] T where
  toFun z := M.rho w z v
  map_add' u z := by
    apply M.inj
    simp only [map_add,M.P_rho,Bracket.add_right,Bracket.add_left]
  map_smul' t z := by
    apply M.inj
    simp only [map_smul,M.P_rho,Bracket.smul_right,Bracket.smul_left,RingHom.id_apply]

theorem P_jac (v w z : T) :
    M.P (M.jac v w z) = ⁅⁅M.P w,M.P z⁆,M.P v⁆ := M.P_rho w z v

end SymmetricPair
end
end PolarHeat
