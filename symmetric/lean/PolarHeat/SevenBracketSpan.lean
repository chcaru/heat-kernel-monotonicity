/-
Closure of all three kinds of root-plane brackets in the real span.
-/
import PolarHeat.SevenPairedBrackets

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

lemma P_P (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a) :
    ⁅P a x,P a y⁆ ∈ alg a := by
  have t := (alg a).add_mem (bracket_pair g hx hy).1 (bracket_pair g hx (root_neg hy)).1
  rw [neg_neg,← map_add] at t
  rw [P,P,comm_rr,Bracket.add_left,Bracket.add_right,Bracket.add_right]
  convert! t using 2
  abel

lemma P_Q (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a) :
    ⁅P a x,Q a y⁆ ∈ alg a := by
  have t := (alg a).sub_mem (bracket_pair g hx hy).2 (bracket_pair g hx (root_neg hy)).2
  rw [neg_neg,← map_sub] at t
  rw [P,Q,comm_ri,sub_eq_add_neg,Bracket.add_left,Bracket.add_right,Bracket.add_right,
    Bracket.neg_right,Bracket.neg_right]
  convert! t using 2
  abel

lemma Q_Q (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a) :
    ⁅Q a x,Q a y⁆ ∈ alg a := by
  have t := (alg a).sub_mem (bracket_pair g hx hy).1 (bracket_pair g hx (root_neg hy)).1
  rw [neg_neg,← map_sub] at t
  rw [Q,Q,comm_ii,Submodule.neg_mem_iff,sub_eq_add_neg,sub_eq_add_neg,Bracket.add_left,
    Bracket.neg_left,Bracket.add_right,Bracket.add_right,Bracket.neg_right,Bracket.neg_right]
  convert! t using 2
  abel

end
end PolarHeat.Seven
