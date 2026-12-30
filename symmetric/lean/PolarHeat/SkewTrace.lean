/-
Invariance and positivity of the negative trace pairing on the infinitesimal isometries.
-/
import PolarHeat.MatrixSymmetricPair
import Mathlib.LinearAlgebra.Trace

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module

/-- The negative trace form is positive definite on the skew subspace. -/
def traceForm (A : H →L[ℝ] H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => -LinearMap.trace ℝ H (A.toLinearMap * B.toLinearMap)
    map_add' := fun B C => by
      simp only [ContinuousLinearMap.toLinearMap_add,mul_add,map_add,neg_add]
    map_smul' := fun t B => by
      simp only [ContinuousLinearMap.toLinearMap_smul,mul_smul_comm,map_smul,
        RingHom.id_apply,smul_neg] }

theorem trace_symm (A B : H →L[ℝ] H) : traceForm A B = traceForm B A :=
  congrArg Neg.neg (LinearMap.trace_mul_comm ℝ A.toLinearMap B.toLinearMap)

theorem trace_invariant (A B C : H →L[ℝ] H) :
    traceForm ⁅A,B⁆ C = traceForm A ⁅B,C⁆ := by
  change -LinearMap.trace ℝ H ((A.toLinearMap * B.toLinearMap - B.toLinearMap * A.toLinearMap) *
    C.toLinearMap) = -LinearMap.trace ℝ H (A.toLinearMap *
      (B.toLinearMap * C.toLinearMap - C.toLinearMap * B.toLinearMap))
  rw [sub_mul,mul_sub,map_sub,map_sub,← mul_assoc,← mul_assoc,
    LinearMap.trace_mul_cycle ℝ A.toLinearMap C.toLinearMap B.toLinearMap]

theorem trace_sq (ha : A ∈ M.g) {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ H) :
    traceForm A A = ∑ i, ‖A (b i)‖^2 := by
  classical
  change -LinearMap.trace ℝ H (A.toLinearMap * A.toLinearMap) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis,Matrix.trace,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
  change -⟪b i,A (A (b i))⟫ = _
  rw [← real_inner_self_eq_norm_sq]
  exact neg_eq_of_add_eq_zero_right (M.skew ha _ _)

theorem trace_pos (ha : A ∈ M.g) (hn : A ≠ 0) : 0 < traceForm A A := by
  let b := stdOrthonormalBasis ℝ H
  rw [M.trace_sq ha b]
  have he : ∃ i, A (b i) ≠ 0 := by
    by_contra! he
    exact hn (ContinuousLinearMap.coe_injective (b.toBasis.ext he))
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hi)⟩

end SymmetricPair
end
end PolarHeat
