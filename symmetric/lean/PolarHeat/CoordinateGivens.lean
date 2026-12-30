/-
Coordinate rotations, including the plane obtained from two rotations with a common first axis.
-/
import PolarHeat.ConjugatedCartanWords
import PolarHeat.GrassmannLinearBlocks

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def givens (p q : ι) (t : ℝ) := flow (oper ι (turn p q)) t

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
lemma givens_swap (p q : ι) (t : ℝ) : givens q p t = givens p q (-t) := by
  rw [givens,givens,turn_flip,map_neg,flow,flow,neg_smul,smul_neg]

lemma givens_star (p q : ι) (t : ℝ) : star (givens p q t) = givens p q (-t) :=
  (turn_skew p q).flow_star _

lemma givens_mem (p q : ι) (t : ℝ) :
    givens p q t ∈ unitary (Op (EuclideanSpace ℝ ι)) := (turn_skew p q).orthogonal _

theorem givens_three {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : CartanMatrix.System T (EuclideanSpace ℝ ι)} {p q k : ι}
    (hp : k ≠ p) (hq : k ≠ q) (h : p ≠ q)
    (a : ∀ t, D.Word (givens k p t)) (b : ∀ t, D.Word (givens k q t)) (t : ℝ) :
    D.Word (givens p q t) := by
  apply CartanMatrix.System.word_triangle (turn_skew k p) a b
  · rw [← oper_bracket,turn_bracket]
    simp [hp.symm,hq,h]
  rw [← oper_bracket,turn_bracket]
  simp [hp,hq,h]

end ThreePlane
end
end PolarHeat
