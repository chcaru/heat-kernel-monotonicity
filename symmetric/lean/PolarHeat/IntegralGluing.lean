/-
Combine local integral identities by partitioning a finite cover by measurable sets.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set

namespace PolarHeat.Riemann
noncomputable section

namespace Sheets

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {p : X → Y}
    {α : Measure X} {β : Measure Y}

theorem combine (hp : Measurable p) {g : X → ℝ} {G : Y → ℝ}
    (hg : Integrable g α) (hG : Integrable G β) {I : Type} {U : I → Set Y}
    (ho : ∀ i, MeasurableSet (U i)) (f : Finset I) (hf : univ ⊆ ⋃ i ∈ f, U i)
    (h : ∀ i s, MeasurableSet s → s ⊆ U i → (∫ x in p ⁻¹' s, g x ∂α) = ∫ y in s, G y ∂β) :
    (∫ x, g x ∂α) = ∫ y, G y ∂β := by
  classical
  suffices ht : ∀ s, MeasurableSet s → s ⊆ ⋃ i ∈ f, U i →
      (∫ x in p ⁻¹' s, g x ∂α) = ∫ y in s, G y ∂β from by
    simpa using ht univ MeasurableSet.univ hf
  clear hf
  induction f using Finset.induction_on with
  | empty =>
    intro s _ hs
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty,subset_empty_iff] at hs
    simp [hs]
  | @insert j f _ ih =>
    intro s hm hs
    rw [Finset.set_biUnion_insert] at hs
    have ht : s \ U j ⊆ ⋃ k ∈ f, U k := fun _ h => (hs h.1).resolve_left h.2
    have hd : Disjoint (s ∩ U j) (s \ U j) := disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
    have hb := hm.diff (ho j)
    rw [← inter_union_sdiff s (U j),preimage_union,
      setIntegral_union (hd.preimage p) (hb.preimage hp) hg.integrableOn hg.integrableOn,
      setIntegral_union hd hb hG.integrableOn hG.integrableOn,
      h j _ (hm.inter (ho j)) inter_subset_right,ih _ hb ht]

end Sheets
end
end PolarHeat.Riemann
