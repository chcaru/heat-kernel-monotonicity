/-
Tangent Jacobi operators are symmetric on commuting pairs. The operators in a single direction have nonnegative spectrum and detect its centralizer.
-/
import PolarHeat.TripleCurvature
import PolarHeat.SkewTrace

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem jac_apply (v w z : T) : M.jac v w z = M.rho w z v := rfl

theorem jac_adjoint (v w z u : T) : ⟪M.jac v w z,u⟫ = ⟪z,M.jac w v u⟫ := by
  rw [M.jac_apply,M.jac_apply,M.rho_symm,real_inner_comm z]

theorem jac_flip (hc : Commute (M.P v) (M.P w)) : M.jac v w = M.jac w v := by
  ext z
  apply M.inj
  rw [M.P_jac,M.P_jac,Bracket.flip (M.P w) (M.P z),Bracket.neg_left,
    Bracket.flip (M.P v) (M.P z),Bracket.neg_left,Bracket.commute hc]

theorem jac_symmetric (hc : Commute (M.P v) (M.P w)) :
    (M.jac v w).IsSymmetric := by
  intro z u
  rw [M.jac_adjoint,M.jac_flip hc]

theorem jac_trace (v w z : T) :
    traceForm (M.P (M.jac v w z)) (M.P z) = traceForm ⁅M.P w,M.P z⁆ ⁅M.P v,M.P z⁆ := by
  rw [M.P_jac,trace_invariant]

theorem jac_eigen_nonneg {a : ℝ} (hz : w ≠ 0)
    (he : M.jac v v w = a • w) : 0 ≤ a := by
  have hp : 0 < traceForm (M.P w) (M.P w) := M.trace_pos (M.mem w)
    (by intro h; exact hz (M.inj (h.trans (map_zero _).symm)))
  have ht := M.jac_trace v v w
  rw [he,map_smul,trace_symm,map_smul,smul_eq_mul] at ht
  apply nonneg_of_mul_nonneg_left _ hp
  rw [ht]
  by_cases hc : ⁅M.P v,M.P w⁆ = 0
  · rw [hc,map_zero]
  exact (M.trace_pos (M.bracket_mem v w).1 hc).le

theorem jac_kernel : M.jac v v w = 0 ↔ Commute (M.P v) (M.P w) := by
  constructor
  · intro he
    have ht := M.jac_trace v v w
    rw [he,map_zero,trace_symm,map_zero] at ht
    by_contra hn
    have hc : ⁅M.P v,M.P w⁆ ≠ 0 := by rw [Ring.lie_def,Ne,sub_eq_zero];exact hn
    exact (M.trace_pos (M.bracket_mem v w).1 hc).ne ht
  intro hc
  apply M.inj
  rw [M.P_jac,Ring.lie_def (M.P v) (M.P w),hc.eq,sub_self,Bracket.zero_left,map_zero]

end SymmetricPair
end
end PolarHeat
