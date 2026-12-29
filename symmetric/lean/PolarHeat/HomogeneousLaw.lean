/-
An invariant probability on a compact symmetric metric space has full support and gives constant Gaussian mass.
-/
import PolarHeat.FlipEquiv
import PolarHeat.WalkKernel
import Mathlib.MeasureTheory.Measure.Support

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


def Invariant (μ : Measure X) := ∀ e : X ≃ᵢ X, MeasurePreserving e μ μ

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem transit (s : Symmetries X) (h : Joined X) (a b : X) : ∃ e : X ≃ᵢ X, e a = b := by
  obtain ⟨g,hg,h₀,h₁⟩ := h a b
  exact ⟨s.reflection h (g (1/2)),by rw [← h₀]; exact (s.midpoint hg).trans h₁⟩

omit [CompactSpace X] [IsProbabilityMeasure μ] in
lemma Invariant.uniform (q : Invariant μ) (s : Symmetries X) (h : Joined X) :
    Uniform μ := by
  intro t _ x y
  obtain ⟨e,rfl⟩ := transit s h x y
  rw [volumeAt,volumeAt,← (q e).integral_comp
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (bump t (e x))]
  simp only [bump,e.dist_eq]

lemma Invariant.support (q : Invariant μ) (s : Symmetries X) (h : Joined X) :
    μ.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨x,hx⟩
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr
    (show μ.support ≠ ∅ from fun he => (IsProbabilityMeasure.ne_zero μ)
      (Measure.support_eq_empty_iff.mp he))
  obtain ⟨e,rfl⟩ := transit s h a x
  rw [← (q e).measure_preimage ho.measurableSet.nullMeasurableSet]
  exact ((Measure.mem_support_iff_forall a).mp ha _
    (e.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hx))).ne'
end
end PolarHeat.Walk
