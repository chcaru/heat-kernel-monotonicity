/-
Assemble finite pairwise orthogonal families of listed Euclidean lattices.
-/
import PolarHeat.FlatInclusion

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y : V} {r : ℝ}

theorem Block.list (h : Block L) : FlatList L :=
  .cons ⟨by simp,fun x _ y hy => by rw [show y = 0 from hy,inner_zero_right]⟩
    h .empty

theorem FlatList.assemble {S : ι → Submodule ℤ V} {s : Set ι}
    (hs : s.Finite) (hf : ∀ i ∈ s, FlatList (S i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x,y⟫ = 0) :
    FlatList (⨆ i ∈ s, S i) := by
  classical
  induction s,hs using Set.Finite.induction_on with
  | empty => simp;exact .empty
  | @insert a s ha _ ih =>
    rw [_root_.iSup_insert]
    have hi := Set.subset_insert a s
    refine Split.join_list ⟨rfl,?_⟩ (hf a (Set.mem_insert a s))
      (ih (fun i h => hf i (hi h)) (fun i h j g => ho i (hi h) j (hi g)))
    intro u hu z hz
    have hz' : z ∈ ⨆ i : s, S i := by rw [iSup_subtype];exact hz
    refine Submodule.iSup_induction _ (motive := fun y => ⟪u,y⟫ = 0) hz' ?_
      (inner_zero_right _) ?_
    · intro j v hv
      exact ho a (Set.mem_insert _ _) _ (hi j.property) (fun e => ha (e.symm ▸ j.property))
        u hu v hv
    intro x y hx hy
    rw [inner_add_right,hx,hy,add_zero]

end
end PolarHeat
