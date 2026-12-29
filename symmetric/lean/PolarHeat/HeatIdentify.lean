/-
Neither the Riemannian probability volume nor the heat kernel at positive times depends on choices.
-/
import PolarHeat.VolumeUnique
import PolarHeat.ClassicalSemigroup
import PolarHeat.DiagonalPeak

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable [MeasurableSpace X] {μ : Measure X} {K F : ℝ → X → X → ℝ} {f : X → ℝ}
    {t u : ℝ} {x : X}

namespace HeatKernel

theorem identify [BorelSpace X] [CompactSpace X] {ν : Measure X}
    (k : HeatKernel E μ K) (l : HeatKernel E ν F) :
    μ = ν ∧ ∀ t, 0 < t → K t = F t := by
  have he := k.volume.unique l.volume
  subst ν
  exact ⟨rfl,fun _ ht => k.unique l ht⟩

lemma source (k : HeatKernel E μ K) : PointSource μ K :=
  fun x _ hf => k.initial hf x

end HeatKernel
end
end PolarHeat.Riemann
