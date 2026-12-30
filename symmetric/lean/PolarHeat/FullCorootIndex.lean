/-
For a full restricted root span the coroot subgroup itself has finite index.
-/
import PolarHeat.ExcludedSpan
import PolarHeat.FiniteSheets

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE

open Deck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}

omit [Fintype ι] in
theorem Deck.compact_of_full (h : curved Q = ⊤) :
    compactPeriods Q Λ = corootSpan Q := by
  refine sup_eq_left.mpr ?_
  intro x hx
  have hi : x ∈ (curved Q)ᗮ := hx.2
  rw [h,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at hi
  exact hi.symm ▸ (corootSpan Q).zero_mem

theorem Deck.coroot_transversal [FiniteDimensional ℝ V] [DiscreteTopology Λ]
    (hc : CentralForm Q Λ) (h : curved Q = ⊤) :
    ∃ (τ : Type) (_ : Fintype τ) (w : τ → V), Transversal Λ (corootSpan Q) w := by
  obtain ⟨τ,ht,w,tr,_⟩ := sheets hc
  exact ⟨τ,ht,w,by rwa [compact_of_full h] at tr⟩
end
end PolarHeat
