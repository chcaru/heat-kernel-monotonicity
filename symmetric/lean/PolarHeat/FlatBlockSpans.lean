/-
The mutually orthogonal real spans of the blocks cover the ambient vector space.
-/
import PolarHeat.FlatBlockDecomposition

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {L : Submodule ℤ V} {S : ι → Submodule ℤ V}

variable (p : Family L S)
include p

lemma Family.perp : OrthogonalFamily ℝ (fun i => hull (S i))
    (fun i => (hull (S i)).subtypeₗᵢ) := by
  intro i j hij x y
  have h : hull (S i) ≤ (hull (S j))ᗮ := by
    refine Submodule.span_le.mpr fun a ha => ?_
    have u : hull (S j) ≤ (ℝ ∙ a)ᗮ := by
      exact Submodule.span_le.mpr fun b hb =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (p.orth j i hij.symm b hb a ha)
    exact (Submodule.mem_orthogonal _ _).mpr
      fun b hb => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (u hb)
  exact ((hull (S j)).mem_orthogonal' _).mp (h x.property) _ y.property

lemma Family.full [DiscreteTopology L] [IsZLattice ℝ L] (x : V) :
    ∃ u : ∀ i, hull (S i), ∑ i, (u i : V) = x := by
  have hx : x ∈ Submodule.span ℝ (L : Set V) := by
    rw [IsZLattice.span_top]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨u,hu,rfl⟩ := p.integral x h
    exact ⟨fun i => ⟨u i,Submodule.subset_span (hu i)⟩,rfl⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨u,rfl⟩ := a
    obtain ⟨v,rfl⟩ := b
    exact ⟨u+v,by simp [sum_add_distrib]⟩
  | smul c x _ a =>
    obtain ⟨u,rfl⟩ := a
    exact ⟨c • u,by simp [smul_sum]⟩
end FlatBlocks
end
end PolarHeat
