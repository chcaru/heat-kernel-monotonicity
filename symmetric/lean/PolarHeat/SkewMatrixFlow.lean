/-
Flows of real skew operators are orthogonal.
-/
import PolarHeat.SkewTraceDefinite

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {A B : Op H}

omit [FiniteDimensional ℝ H] in
lemma Skew.add (h : Skew A) (g : Skew B) : Skew (A+B) := by
  intro x y
  simp only [add_apply,inner_add_right,inner_add_left]
  linarith [h x y,g x y]

omit [FiniteDimensional ℝ H] in
lemma Skew.smul (h : Skew A) (t : ℝ) : Skew (t • A) := by
  intro x y
  rw [smul_apply,smul_apply,
    real_inner_smul_left,real_inner_smul_right,← mul_add,h,mul_zero]

lemma Skew.transpose (h : Skew A) : star A = -A := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,neg_apply,inner_neg_left]
  exact eq_neg_of_add_eq_zero_left (h x y)

lemma Skew.flow_star (h : Skew A) (t : ℝ) : star (flow A t) = flow A (-t) := by
  rw [flow,NormedSpace.star_exp,(h.smul t).transpose,flow,neg_smul]

theorem Skew.orthogonal (h : Skew A) (t : ℝ) : flow A t ∈ unitary (Op H) := by
  exact ⟨by rw [h.flow_star,reverse'],by rw [h.flow_star,MatrixFlow.reverse]⟩

end CartanMatrix
end
end PolarHeat
