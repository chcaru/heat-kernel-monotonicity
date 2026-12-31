/-
A sum of shortest representatives in the separate blocks is a shortest representative in the parent lattice.
-/
import PolarHeat.FlatBlockSpans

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

abbrev group (A : Submodule ℤ V) := periodsIn A (hull A)

lemma Family.square (u : ∀ i, hull (S i)) :
    ‖∑ i, (u i : V)‖^2 = ∑ i, ‖u i‖^2 :=
  p.perp.norm_sum u univ

lemma Family.cell {u : ∀ i, hull (S i)} (h : ∀ i, InCell (group (S i)) (u i)) :
    InCell L (∑ i, (u i : V)) := by
  refine ⟨L.zero_mem,?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := p.integral y hy
  let v : ∀ i, hull (S i) := fun i => ⟨a i,Submodule.subset_span (ha i)⟩
  rw [sub_zero,← sum_sub_distrib]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change _ ≤ ‖∑ i, ((u i - v i : hull (S i)) : V)‖^2
  rw [p.square u,p.square (fun i => u i - v i)]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa only [sub_zero] using (h i).2 (v i) (ha i)
end FlatBlocks
end
end PolarHeat
