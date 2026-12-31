/-
Choose one polynomial majorant on a compact space from bounds on arbitrary neighbourhoods.
-/
import PolarHeat.FiniteJetGrowth

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil

theorem compact_powers {X : Type} [TopologicalSpace X] [CompactSpace X]
    {P : ℝ → X → ℝ → Prop}
    (mono : ∀ t x, Monotone (P t x))
    (h : ∀ x, ∃ S ∈ 𝓝 x, ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ z ∈ S, P t z (C / t^m)) :
    ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ x, P t x (C / t^m) := by
  choose S hs m C hC hP using h
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (S x))
    (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hs x)⟩)
  obtain ⟨N,B,hB,hb⟩ := finite_powers f m C hC
  refine ⟨N,B,hB,?_⟩
  intro t ht x
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hf (Set.mem_univ x))
  exact mono t x (hb t ht i hi) (hP i t ht x (interior_subset hx))

end Stencil
end
end PolarHeat.Geometry
