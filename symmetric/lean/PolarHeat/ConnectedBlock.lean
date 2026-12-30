/-
Restriction to a single root component is spanning and connected.
-/
import PolarHeat.RootRestriction
import PolarHeat.CouplingTheorem

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

namespace Deck

open PDE
variable {ι : Type} {R : ι → Factor V} {Q : Submodule ℤ V} {i j : ι}

/-- Nonempty, spanning and connected by chains of nonorthogonal roots. -/
structure RootConnected (R : ι → Factor V) : Prop where
  some : Nonempty ι
  full : curved R = ⊤
  join : ∀ i j, linked R i j

theorem of_block (nz : ∀ i, (R i).a ≠ 0) (hj : (R j).a ∈ block R i) : linked R i j :=
  by_contra fun hn => nz j (inner_self_eq_zero.mp
    (block_orthogonal hn hj (linked.refl _ _).mem))

theorem block_span (i : ι) : curved (rootsIn R (block R i)) = ⊤ := by
  let B := block R i
  apply Submodule.map_injective_of_injective B.subtype_injective
  apply le_antisymm (Submodule.map_mono le_top)
  rw [Submodule.map_subtype_top,curved,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro v ⟨j,hj,rfl⟩
  exact Submodule.subset_span ⟨_,Set.mem_range_self (⟨j,hj.mem⟩ : Members R B),rfl⟩

theorem lift_link {a b : ι} (h : linked R a b) :
    ∀ (ha : linked R i a) (hb : linked R i b),
    linked (rootsIn R (block R i)) ⟨a,ha.mem⟩ ⟨b,hb.mem⟩ := by
  induction h with
  | rel x y he => exact fun _ _ => Relation.EqvGen.rel _ _ he
  | refl x => exact fun _ _ => linked.refl _ _
  | symm _ _ _ ih => exact fun ha hb => (ih hb ha).rev
  | trans _ _ _ h _ ih jh =>
    intro ha hb
    exact (ih ha (ha.join h)).join (jh (ha.join h) hb)

theorem connected_block (nz : ∀ i, (R i).a ≠ 0) (i : ι) :
    RootConnected (rootsIn R (block R i)) := by
  refine ⟨⟨⟨i,(linked.refl _ _).mem⟩⟩,block_span _,fun a b => ?_⟩
  have ha := of_block nz a.2
  have hb := of_block nz b.2
  exact lift_link (ha.rev.join hb) ha hb

end Deck
end
end PolarHeat
