/-
Average the two string orientations to obtain an operator commuting with the Weyl action.
-/
import PolarHeat.StringReversal
import PolarHeat.WeylAverage

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

lemma group.invariant (w : Weyl R) (k : group R) : InvariantMass R k.val := by
  refine group.generate (P := fun T => InvariantMass R T) (fun _ _ => rfl) ?_ k.property
  intro i T _ h g hg
  have he : Function.Even (g ∘ reflect (R i).a) := by
    intro v
    simp only [Function.comp_apply,map_neg,hg _]
  exact (h (g ∘ reflect (R i).a) he).trans (w i g hg)

def edges (v : V) (g : V → ℝ) (a : V) :=
  |⟪v,a⟫| * ((row a v g + row (-a) v g) / 2)

def symAction (R : ι → Factor V) (v : V) (g : V → ℝ) :=
  energy R v * g v + mass R (edges v g)

omit [Fintype ι] in
lemma edges_even (v : V) (g : V → ℝ) : Function.Even (edges v g) := by
  intro a
  rw [edges,edges,inner_neg_right,abs_neg,neg_neg,add_comm]

lemma symAction_comp (w : Weyl R) (k : group R) (v : V) (g : V → ℝ) :
    symAction R v (g ∘ k.val) = symAction R (k.val v) g := by
  have he : edges v (g ∘ k.val) = edges (k.val v) g ∘ k.val := by
    funext a
    rw [Function.comp_apply,edges,edges,mapped_row,mapped_row,map_neg,k.val.inner_map_map]
  rw [symAction,symAction,he,group.invariant w k _ (edges_even _ _),group.preserves k w]
  rfl

end
end PolarHeat.Harmonic
