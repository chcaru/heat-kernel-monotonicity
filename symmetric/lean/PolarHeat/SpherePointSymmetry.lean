/-
A pair of orthogonal reflections reverses the two central coordinates simultaneously.
-/
import PolarHeat.RoundParametrization

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

def turn (x y : UnitVec E) : UnitVec E :=
  ⟨(ℝ ∙ x.val).reflection y.val,by rw [LinearIsometryEquiv.norm_map,y.property]⟩

def flip (a b : Pair E) : Pair E := (turn a.1 b.1,turn a.2 b.2)

lemma turn_self (x : UnitVec E) : turn x x = x :=
  Subtype.ext (reflection_mem_subspace_eq_self (mem_span_singleton_self _))

lemma turn_invol (x y : UnitVec E) : turn x (turn x y) = y :=
  Subtype.ext (reflection_reflection _ _)

lemma turn_anti (x y : UnitVec E) : turn x (opposite y) = opposite (turn x y) :=
  Subtype.ext (map_neg _ _)

lemma flip_self (a : Pair E) : flip a a = a :=
  Prod.ext (turn_self _) (turn_self _)

lemma flip_flip (a b : Pair E) : flip a (flip a b) = b :=
  Prod.ext (turn_invol _ _) (turn_invol _ _)

lemma flip_anti (a b : Pair E) : flip a (anti b) = anti (flip a b) :=
  Prod.ext (turn_anti _ _) (turn_anti _ _)

lemma flip_cost (a b c : Pair E) : pairCost r ρ (flip a b) (flip a c) = pairCost r ρ b c := by
  simp only [pairCost,arc,flip,turn,LinearIsometryEquiv.inner_map_map]

namespace Frames
variable (s : Frames E F)

lemma turn_graph (x : UnitVec E) (v : F) : turn x (s.graph x v) = s.graph x (-v) := by
  have hh : (ℝ ∙ x.val).reflection (s.head x v) = s.head x (-v) := by
    rw [head,head,map_add,reflection_mem_subspace_eq_self (mem_span_singleton_self _),
      reflection_mem_subspace_orthogonalComplement_eq_neg
        (mem_orthogonal_singleton_iff_inner_right.mpr (s.perp x v)),map_neg]
  apply Subtype.ext
  simp only [turn,graph,map_smul,← hh,LinearIsometryEquiv.norm_map]

lemma flip_pair (r ρ : ℝ) (a : Pair E) (z : Two F) : flip a (s.pair r ρ a z) = s.pair r ρ a (-z) := by
  simp [flip,pair,parametrization,s.turn_graph]
end Frames
end
end PolarHeat.Round
