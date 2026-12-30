/-
Products of skew exponentials preserve vector inner products and norms.
-/
import PolarHeat.GivensCoordinates

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma preserve_inner {A : Op (EuclideanSpace ℝ ι)} (h : A ∈ unitary (Op (EuclideanSpace ℝ ι)))
    (x y : EuclideanSpace ℝ ι) : ⟪A x,A y⟫ = ⟪x,y⟫ := by
  have he : ContinuousLinearMap.adjoint A (A x) = x := by
    rw [← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,h.1,one_apply_eq_self]
  rw [← ContinuousLinearMap.adjoint_inner_left,he]

lemma unit_norm (i : ι) : ‖unit i‖ = 1 := by
  have he := unit_inner (unit i) i
  rw [real_inner_self_eq_norm_sq,unit_apply,if_pos rfl] at he
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg (unit i)])

omit [DecidableEq ι] in
lemma preserve_norm {A : Op (EuclideanSpace ℝ ι)} (h : A ∈ unitary (Op (EuclideanSpace ℝ ι)))
    (x : EuclideanSpace ℝ ι) : ‖A x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,preserve_inner h])

end ThreePlane
end
end PolarHeat
