/-
Smooth selection with pointwise convex constraints imposed on a compact set.
-/
import ClassicalGroups.ImplicitSymmetry
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


omit [FiniteDimensional ℝ V] in
theorem glue {K : Set E} (hk : IsCompact K) (p : E → V → Prop)
    (hc : ∀ x, Convex ℝ {v | p x v})
    (hl : ∀ x ∈ K, ∃ g : E → V, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ g y ∧ (y ∈ K → p y (g y))) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, p x (g x) := by
  let t := fun x => {v | x ∈ K → p x v}
  have cv (x) : Convex ℝ (t x) := by
    by_cases h : x ∈ K
    · simpa [t,h] using hc x
    simpa [t,h] using (convex_univ (𝕜 := ℝ) (E := V))
  have hloc (x : E) : ∃ g : E → V, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ g y ∈ t y := by
    by_cases h : x ∈ K
    · exact hl x h
    refine ⟨fun _ => 0,?_⟩
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with _ hy
    exact ⟨contDiffAt_const,fun z => (hy z).elim⟩
  have loc : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ g, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x
    obtain ⟨g,hg⟩ := hloc x
    exact ⟨_,hg,g,fun y hy => hy.1.contDiffWithinAt,fun y hy => hy.2⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
    (modelWithCornersSelf ℝ E) cv fun x => by
      obtain ⟨U,hu,g,hs,h⟩ := loc x
      exact ⟨U,hu,g,contMDiffOn_iff_contDiffOn.mpr hs,h⟩
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,hg⟩
end
end HeatKernel.ClassicalGroups.Matching
