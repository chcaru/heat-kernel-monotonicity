/-
Existence and comparison of measures from a finite cover by compatible patches.
-/
import PolarHeat.VolumePatch

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace Volume

variable {X ι : Type} [MeasurableSpace X] {S : ι → Set X}

/-- Assemble consistent local measures without any finiteness assumption on their mass. -/
theorem glue (p : ι → Measure X) (ho : ∀ i, MeasurableSet (S i))
    (hag : ∀ i j s, MeasurableSet s → s ⊆ S i → s ⊆ S j → p i s = p j s)
    (f : Finset ι) (hf : Set.univ ⊆ ⋃ i ∈ f, S i) :
    ∃ μ : Measure X, ∀ i s, MeasurableSet s → s ⊆ S i → μ s = p i s := by
  classical
  suffices h : ∃ μ : Measure X, ∀ i s, MeasurableSet s → s ⊆ S i →
      s ⊆ ⋃ j ∈ f, S j → μ s = p i s by
    obtain ⟨μ,hμ⟩ := h
    exact ⟨μ,fun i s hm hi => hμ i s hm hi ((Set.subset_univ s).trans hf)⟩
  clear hf
  induction f using Finset.induction_on with
  | empty =>
    refine ⟨0,fun i s _ _ hs => ?_⟩
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,
      Set.subset_empty_iff] at hs
    simp [hs]
  | @insert j f _ ih =>
    obtain ⟨μ,hμ⟩ := ih
    refine ⟨(p j).restrict (S j) + μ.restrict (S j)ᶜ,fun i s hm hi hs => ?_⟩
    rw [Finset.set_biUnion_insert] at hs
    have ht : s ∩ (S j)ᶜ ⊆ ⋃ k ∈ f, S k :=
      fun _ h => (hs h.1).resolve_left h.2
    rw [Measure.add_apply,Measure.restrict_apply hm,Measure.restrict_apply hm,
      hag j i _ (hm.inter (ho j)) Set.inter_subset_right (Set.inter_subset_left.trans hi),
      hμ i _ (hm.inter (ho j).compl) (Set.inter_subset_left.trans hi) ht]
    exact measure_inter_add_sdiff s (ho j)

lemma local_to_global (μ ν : Measure X) (ho : ∀ i, MeasurableSet (S i))
    (f : Finset ι) (hf : Set.univ ⊆ ⋃ i ∈ f, S i)
    {U : Set X} (hu : MeasurableSet U)
    (hag : ∀ i s, MeasurableSet s → s ⊆ S i → s ⊆ U → μ s = ν s) :
    μ U = ν U := by
  classical
  suffices h : ∀ s, MeasurableSet s → s ⊆ U → s ⊆ ⋃ j ∈ f, S j → μ s = ν s from
    h U hu Set.Subset.rfl ((Set.subset_univ U).trans hf)
  clear hf
  induction f using Finset.induction_on with
  | empty =>
    intro s _ _ hs
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,
      Set.subset_empty_iff] at hs
    simp [hs]
  | @insert j f _ ih =>
    intro s hm hi hs
    rw [Finset.set_biUnion_insert] at hs
    have ht : s \ S j ⊆ ⋃ k ∈ f, S k := fun _ h => (hs h.1).resolve_left h.2
    rw [← measure_inter_add_sdiff s (ho j) (μ := μ),← measure_inter_add_sdiff s (ho j) (μ := ν),
      hag j _ (hm.inter (ho j)) Set.inter_subset_right (Set.inter_subset_left.trans hi),
      ih _ (hm.diff (ho j)) (Set.sdiff_subset.trans hi) ht]

end Volume

end
end PolarHeat.Riemann
