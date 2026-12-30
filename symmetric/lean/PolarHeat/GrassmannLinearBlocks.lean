/-
Pass between real matrices and continuous endomorphisms with the standard Euclidean inner product.
-/
import PolarHeat.GrassmannPole

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

theorem oper_trace (A : Matrix ι ι ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι) ((oper ι) A).toLinearMap = A.trace := by
  let b := EuclideanSpace.basisFun ι ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  change ((oper ι).symm ((oper ι) A)).trace = _
  rw [StarAlgEquiv.symm_apply_apply]

lemma block_skew (Z : Tangent s) : Skew (oper (Index s) (block Z)) := by
  intro x y
  have he : star (oper (Index s) (block Z)) = -oper (Index s) (block Z) := by
    rw [← map_star,block_star,map_neg]
  rw [ContinuousLinearMap.star_eq_adjoint] at he
  rw [← ContinuousLinearMap.adjoint_inner_left,he,_root_.neg_apply,inner_neg_left,neg_add_cancel]

lemma oper_bracket (A B : Matrix ι ι ℝ) :
    oper ι ⁅A,B⁆ = ⁅oper ι A,oper ι B⁆ := by
  rw [Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul]

end ThreePlane
end
end PolarHeat
