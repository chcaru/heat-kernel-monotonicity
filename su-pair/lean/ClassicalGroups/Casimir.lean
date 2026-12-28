/-
Two contractions for the trace metric. The sign distinguishing the
orthogonal and symplectic Casimir comes from the square of the antiunitary.
-/
import ClassicalGroups.Completeness

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open InnerProductSpace

namespace Axes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Anti E} {X : ι → Op E}
variable (h : Axes T X)

include h

theorem pair (A B : Op E) :
    ∑ i, tr (A * X i) * tr (B * X i) = tr (B * (T.dual A - A)) := by
  rw [← h.contract_all A,mul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_smul_comm,map_smul,smul_eq_mul,tr_mul A]

theorem sandwich_rank (u v : E) : ∑ i, X i * rankOne ℂ u v * X i =
    T.sign • T.dual (rankOne ℂ u v) - tr (rankOne ℂ u v) • (1 : Op E) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  have hc := congrArg (fun A : Op E => ⟪v,A y⟫_ℂ) (h.contract_all (rankOne ℂ u x))
  have he : ⟪v,T x⟫_ℂ = T.sign * ⟪x,T v⟫_ℂ := by
    have hh := congrArg (starRingEnd ℂ) (T.swap v x)
    have hz : conj T.sign = T.sign := T.parity.elim (fun h => by rw [h];simp)
      (fun h => by rw [h];simp)
    simpa only [map_mul,hz,inner_conj_symm] using hh.symm
  simp only [_root_.sum_apply,tr_rank_mul,_root_.smul_apply,
    Anti.dual_rank,_root_.sub_apply,rankOne_apply,inner_sum,inner_sub_right,
    inner_smul_right,he] at hc
  simp only [_root_.sum_apply,mul_apply_eq_comp,Anti.dual_rank,tr_rank,_root_.smul_apply,
    _root_.sub_apply,one_apply_eq_self,rankOne_apply,map_smul,inner_sum,
    inner_sub_right,inner_smul_right]
  simp_rw [mul_comm (⟪v,X _ y⟫_ℂ)]
  rw [hc]
  ring

theorem sandwich (A : Op E) :
    ∑ i, X i * A * X i = T.sign • T.dual A - tr A • (1 : Op E) := by
  let b := stdOrthonormalBasis ℂ E
  rw [← rank_sum A b]
  simp only [mul_sum,sum_mul,map_sum,smul_sum,sum_smul,← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => h.sandwich_rank _ _

theorem square_sum :
    ∑ i, X i * X i = (T.sign - (Module.finrank ℂ E:ℂ)) • (1 : Op E) := by
  have h1 : T.dual 1 = 1 := by simp [Anti.dual_def]
  simpa only [mul_one,tr_one,h1,sub_smul] using h.sandwich 1
end Axes

end Polar
end
end HeatKernel.ClassicalGroups
