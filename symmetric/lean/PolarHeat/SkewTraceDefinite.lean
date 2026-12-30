/-
Definiteness of the trace form for arbitrary real skew operators.
-/
import PolarHeat.SkewTrace
import PolarHeat.CommutatorCalculus

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

abbrev Op (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] := H →L[ℝ] H
def Skew (A : Op H) := ∀ u v, ⟪u,A v⟫ + ⟪A u,v⟫ = 0

variable {A B : Op H}

omit [FiniteDimensional ℝ H] in
lemma Skew.bracket (a : Skew A) (b : Skew B) : Skew ⁅A,B⁆ := by
  intro x y
  simp only [Ring.lie_def,sub_apply,mul_apply_eq_comp,
    inner_sub_right,inner_sub_left]
  linarith [a x (B y),b x (A y),a (B x) y,b (A x) y]

theorem Skew.square (ha : Skew A) {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ H) :
    traceForm A A = ∑ i, ‖A (b i)‖^2 := by
  classical
  change -LinearMap.trace ℝ H (A.toLinearMap * A.toLinearMap) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis,Matrix.trace,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
  change -⟪b i,A (A (b i))⟫ = _
  rw [← real_inner_self_eq_norm_sq]
  exact neg_eq_of_add_eq_zero_right (ha _ _)

theorem Skew.positive (ha : Skew A) (hn : A ≠ 0) : 0 < traceForm A A := by
  let b := stdOrthonormalBasis ℝ H
  rw [ha.square b]
  have he : ∃ i, A (b i) ≠ 0 := by
    by_contra! he
    exact hn (ContinuousLinearMap.coe_injective (b.toBasis.ext he))
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hi)⟩

end CartanMatrix
end
end PolarHeat
