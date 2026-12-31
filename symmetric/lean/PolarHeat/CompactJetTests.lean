/-
The finite derivative test works even when the different jets involve different connected components.
-/
import PolarHeat.DisconnectedHeatKernel

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ}

variable (D : FundamentalSolution E μ K) {t : ℝ}
include D

theorem all_rigidity :
    (∀ {J : Type} [Fintype J] (c : J → ℝ) (p q : J → TestJet E X),
    let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
    AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
    (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
      ∀ t, 0 < t → f t = 0) ∧
    ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t)) := by
  intro J h c p q
  exact (classical D).jet_rigidity (fun _ ht => balance D ht) (regular D) c p q

end Components
end
end PolarHeat.Riemann
