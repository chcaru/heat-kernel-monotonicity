/-
Passing to the limit in both orders of Gaussian testing gives the pairing identity.
-/
import PolarHeat.IntegratedProbe
import PolarHeat.PositiveGaussianMass
import PolarHeat.GlobalReading

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

include v

theorem volume_smooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (reading E (functional μ 1)) :=
  (stationary v).smooth (positive_law (fun _ => zero_le_one)) one_pos

def massMap (v : ProbabilityVolume E μ) : C(X,ℝ) :=
  ⟨_, (volume_smooth v).continuous⟩

theorem sweep_limit (g : C(X,ℝ)) :
    Tendsto (fun s => sweep μ (halfDim E) s g) (𝓝[>] 0) (𝓝 (g * massMap v)) := by
  apply testing
  intro x
  simp only [sweep_apply]
  exact weighted_probe _ (positive_law (fun _ => zero_le_one)) g tendsto_fst tendsto_snd
    (probe_mass v tendsto_snd tendsto_fst)

include ev
theorem Evolution.pairing (hl : Positive l) (ht : 0 < t) (g : C(X,ℝ)) :
    A t (g * massMap v) = ∫ y, g y * reading E (A t) y ∂μ := by
  let h : C(X,ℝ) := ⟨_, (ev.smooth hl ht).continuous⟩
  have hh : Tendsto (fun s => Diffusion.sample (halfDim E) s (A t)) (𝓝[>] 0) (𝓝 h) :=
    testing fun x => ev.probe_limit hl ht tendsto_snd tendsto_fst
  have ha := (A t).continuous.continuousAt.tendsto.comp (sweep_limit v g)
  have hb := (functional μ g).continuous.continuousAt.tendsto.comp hh
  refine (tendsto_nhds_unique_of_eventuallyEq ha hb
    (Eventually.of_forall fun s => observe_sweep _ s g)).trans (apply_integral _ _ _)

end
end PolarHeat.Riemann.Diffusion
