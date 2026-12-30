/-
Generators of elementary rotations of a coordinate plane.
-/
import PolarHeat.CartanWords
import Mathlib.Analysis.CStarAlgebra.Matrix

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev oper (ι : Type) [Fintype ι] [DecidableEq ι] :=
  toEuclideanCLM (n := ι) (𝕜 := ℝ)

def turn (p q : ι) : Matrix ι ι ℝ := single q p 1 - single p q 1

omit [Fintype ι] in
lemma turn_flip (p q : ι) : turn q p = -turn p q := by rw [turn,turn,neg_sub]

omit [Fintype ι] in
lemma turn_transpose (p q : ι) : (turn p q)ᵀ = -turn p q := by
  rw [turn,transpose_sub,transpose_single,transpose_single,neg_sub]

lemma turn_skew (p q : ι) : Skew (oper ι (turn p q)) := by
  intro x y
  have he : star (oper ι (turn p q)) = -oper ι (turn p q) := by
    rw [← map_star,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      turn_transpose,map_neg]
  rw [ContinuousLinearMap.star_eq_adjoint] at he
  rw [← ContinuousLinearMap.adjoint_inner_left,he,_root_.neg_apply,inner_neg_left,neg_add_cancel]

lemma unit_mul (p q a b : ι) :
    (single p q 1 : Matrix ι ι ℝ) * single a b 1 =
      if q = a then single p b 1 else 0 := by
  split
  next e => subst q;rw [single_mul_single_same,one_mul]
  next h => exact single_mul_single_of_ne _ _ _ _ h _

end ThreePlane
end
end PolarHeat
