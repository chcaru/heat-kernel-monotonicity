/-
Read orthonormal frame columns as Euclidean unit vectors.
-/
import PolarHeat.GivensFrame
import PolarHeat.GrassmannOrigin

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

def vector (A : Frame s) (i : Fin 3) : Space s := WithLp.toLp 2 fun k => A k i

lemma vector_inner {A : Frame s} (h : Stiefel A) (i j : Fin 3) :
    ⟪vector A i,vector A j⟫ = if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  change (∑ k, A k i * A k j) = _
  have he := congrArg (fun U : Matrix (Fin 3) (Fin 3) ℝ => U i j) h
  simpa [Matrix.mul_apply,Matrix.one_apply] using he

lemma vector_norm {A : Frame s} (h : Stiefel A) (i : Fin 3) : ‖vector A i‖ = 1 := by
  have he := vector_inner h i i
  rw [if_pos rfl,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg (vector A i)])

end ThreePlane
end
end PolarHeat
