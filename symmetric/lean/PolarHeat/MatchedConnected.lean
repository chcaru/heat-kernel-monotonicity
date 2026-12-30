/-
A signed isometry of root systems preserves connectivity and full span.
-/
import PolarHeat.MatchedCoroot
import PolarHeat.ConnectedBlock

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} {Q : ι → Factor V} {P : κ → Factor W}
open Deck
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)
include r

theorem linked_map {i j : ι} (h : linked Q i j) : linked P (r.index i) (r.index j) := by
  induction h with
  | refl x => exact linked.refl _ _
  | symm _ _ _ ih => exact ih.rev
  | trans _ _ _ _ _ ih jh => exact ih.join jh
  | rel x y he =>
    apply Relation.EqvGen.rel
    intro e
    apply he
    rw [← A.inner_map_map (Q x).a (Q y).a]
    rcases r.sign x with h|h <;> rcases r.sign y with g|g <;>
      rw [h,g] <;> simp only [inner_neg_left,inner_neg_right,e,neg_zero]

theorem curved_map (h : curved Q = ⊤) : curved P = ⊤ := by
  have hl : (curved Q).map A.toLinearEquiv.toLinearMap ≤ curved P := by
    rw [curved,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    have hm : (P (r.index i)).a ∈ curved P := Submodule.subset_span (Set.mem_range_self _)
    change A (Q i).a ∈ curved P
    rcases r.sign i with e|e
    · exact e.symm ▸ hm
    rw [e]
    exact (curved P).neg_mem hm
  rw [h,Submodule.map_top,LinearEquiv.range] at hl
  exact top_unique hl

theorem connected (h : RootConnected Q) : RootConnected P := by
  refine ⟨h.some.map r.index,r.curved_map h.full,fun i j => ?_⟩
  obtain ⟨a,rfl⟩ := r.index.surjective i
  obtain ⟨b,rfl⟩ := r.index.surjective j
  exact r.linked_map (h.join a b)

end JacobiFrame.RootMatch
end
end PolarHeat
