/-
Trace on the ambient algebra of complex endomorphisms and its
positive real form. The chosen scaling is one half of the trace.
-/
import ClassicalGroups.Structure

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open InnerProductSpace

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

variable {ι : Type*} [Fintype ι]

def tr : Op E →ₗ[ℂ] ℂ where
  toFun A := LinearMap.trace ℂ E A.toLinearMap
  map_add' _ _ := map_add (LinearMap.trace ℂ E) _ _
  map_smul' _ _ := map_smul (LinearMap.trace ℂ E) _ _

theorem tr_basis (A : Op E) (b : OrthonormalBasis ι ℂ E) :
    tr A = ∑ i, ⟪b i,A (b i)⟫_ℂ :=
  LinearMap.trace_eq_sum_inner _ b

variable [FiniteDimensional ℂ E]

@[simp] theorem tr_one : tr (1 : Op E) = Module.finrank ℂ E :=
  LinearMap.trace_one ℂ E

omit [FiniteDimensional ℂ E] in
theorem tr_mul (A B : Op E) : tr (A * B) = tr (B * A) :=
  LinearMap.trace_mul_comm ℂ A.toLinearMap B.toLinearMap

omit [FiniteDimensional ℂ E] in
theorem tr_cycle (A B C : Op E) : tr (A * B * C) = tr (C * A * B) :=
  LinearMap.trace_mul_cycle ℂ A.toLinearMap B.toLinearMap C.toLinearMap

@[simp] theorem tr_rank (x y : E) : tr (rankOne ℂ x y) = ⟪y,x⟫_ℂ :=
  trace_rankOne x y

theorem tr_rank_mul (A : Op E) (x y : E) : tr (A * rankOne ℂ x y) = ⟪y,A x⟫_ℂ := by
  have h : A * rankOne ℂ x y = rankOne ℂ (A x) y := by
    ext; simp [rankOne_apply]
  rw [h,tr_rank]

omit [FiniteDimensional ℂ E] in
theorem rank_sum (A : Op E) (b : OrthonormalBasis ι ℂ E) :
    ∑ i, rankOne ℂ (A (b i)) (b i) = A := by
  ext x
  conv_rhs => rw [← b.sum_repr x]
  simp only [_root_.sum_apply,rankOne_apply,map_sum, map_smul,
    OrthonormalBasis.repr_apply_apply]

@[simp] theorem tr_star (A : Op E) : tr (star A) = conj (tr A) := by
  let b := stdOrthonormalBasis ℂ E
  rw [tr_basis _ b,tr_basis _ b,map_sum]
  simp [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem tr_energy (A : Op E) (b : OrthonormalBasis ι ℂ E) :
    (tr (star A * A)).re = ∑ i, ‖A (b i)‖^2 := by
  rw [tr_basis _ b,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (A (b i))

theorem tr_energy_nn (A : Op E) : 0 ≤ (tr (star A * A)).re := by
  rw [tr_energy _ (stdOrthonormalBasis ℂ E)]
  positivity

theorem tr_energy_eq_zero (A : Op E) (h : (tr (star A * A)).re = 0) : A = 0 := by
  let b := stdOrthonormalBasis ℂ E
  rw [tr_energy _ b] at h
  have he (i) : A (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ i)))
  ext x
  rw [← b.sum_repr x]
  simp [he]
end Polar
end
end HeatKernel.ClassicalGroups
