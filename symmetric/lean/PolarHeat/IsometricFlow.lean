/-
Smooth one-parameter groups of isometries obtained by exponentiating in the full embedding.
-/
import PolarHeat.EmbeddedOrbitVelocity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

structure IsometricFlow (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] (g : ℝ → X ≃ᵢ X) : Prop where
  zero : g 0 = 1
  add : ∀ s t, g (s+t) = g s * g t
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun p : ℝ × X => g p.1 p.2)
  curve : ∀ x, ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t => g t x)

variable [CompactSpace X] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem smooth_group (h : Full E b) {A : H →L[ℝ] H} (ha : A ∈ h.algebra) :
    IsometricFlow E (fun t => h.move (flow A t)) := by
  constructor
  · ext x; simp [h.move_one]
  · intro s t; ext x; exact h.orbit_add ha s t x
  · have hc : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × X => p.1) := contMDiff_fst
    have hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,H →L[ℝ] H) ∞ (flow A) :=
      contMDiff_iff_contDiff.mpr (MatrixFlow.smooth.comp (contDiff_id.smul contDiff_const))
    let f := fun p : ℝ × X => h.move (flow A p.1) p.2
    have hu : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,H) ∞ (b ∘ f) := by
      simp only [Function.comp_def,f,h.move_apply (h.member ha _)]
      exact (hf.comp hc).clm_apply (h.smooth.comp contMDiff_snd)
    have hh : Continuous f :=
      (h.smooth.continuous.isClosedEmbedding h.inj).isEmbedding.continuous_iff.mpr hu.continuous
    intro y
    obtain ⟨g,hg,hU⟩ := h.inverse (f y)
    apply (hg.comp y (hu y)).congr_of_eventuallyEq
    filter_upwards [(hh.tendsto _).eventually hU] with z hz using hz.symm
  exact h.orbit_smooth ha

end
end PolarHeat.Riemann
