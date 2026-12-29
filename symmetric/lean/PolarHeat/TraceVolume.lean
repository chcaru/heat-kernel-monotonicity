/-
The pushforward is a full-support invariant probability for the base symmetries.
-/
import PolarHeat.TraceKernel
import PolarHeat.WalkSemigroup

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric

variable {A X : Type} [MetricSpace A] [MetricSpace X] {p : A → X}
    {ι : Type} [Fintype ι] {U : ι → A ≃ᵢ A} {K : ℝ → A → A → ℝ}


namespace FiniteCover
variable (c : FiniteCover p U)
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure A} [IsProbabilityMeasure μ]


omit [Fintype ι]
include c

lemma probability : IsProbabilityMeasure (μ.map p) :=
  Measure.isProbabilityMeasure_map c.continuous.measurable.aemeasurable

omit [IsProbabilityMeasure μ]

lemma full [μ.IsOpenPosMeasure] : (μ.map p).IsOpenPosMeasure := by
  constructor
  intro s ho hs
  rw [Measure.map_apply c.continuous.measurable ho.measurableSet]
  exact ((ho.preimage c.continuous).measure_pos μ (hs.preimage c.onto)).ne'

lemma integral {f : X → ℝ} (h : Continuous f) :
    ∫ u,f u ∂μ.map p = ∫ a,f (p a) ∂μ :=
  integral_map c.continuous.measurable.aemeasurable h.aestronglyMeasurable

lemma uniform (h : Walk.Invariant μ) (S : Symmetries A) (T : Symmetries X) :
    Walk.Uniform (μ.map p) := by
  intro t _ x y
  obtain ⟨g,hg,h₀,h₁⟩ := c.downstairs x y
  obtain ⟨m,hm⟩ := c.onto (g (1/2))
  let e := S.reflection c.upstairs m
  rw [Walk.volumeAt,Walk.volumeAt,c.integral (Walk.bump_row t x),c.integral (Walk.bump_row t y),
    ← (h e).integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun a => Walk.bump t y (p a))]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have he : p (e a) = T.flip (g (1/2)) (p a) := by
    rw [← hm];exact c.respects S T m a
  have hx : T.flip (g (1/2)) x = y := by rw [← h₀,T.midpoint hg,h₁]
  dsimp only
  rw [he,Walk.bump,Walk.bump,← hx,(T.isometry _).dist_eq]

end FiniteCover
end
end PolarHeat
