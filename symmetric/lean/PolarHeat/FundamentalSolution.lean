/-
The initial condition is tested only against smooth functions. There is no assumption of positivity or of a semigroup law.
-/
import PolarHeat.PointEquation

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    {K F : ℝ → X → X → ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

/-- A classical solution on the open half-line with distributional
initial value the unit mass at one prescribed point. -/
structure DeltaSolution (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] (μ : Measure X) (o : X) (u : ℝ → X → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Set.Ioi (0:ℝ) ×ˢ Set.univ)
  twice : ∀ t, 0 < t → Twice E (u t)
  equation : ∀ t, 0 < t → ∀ x, HasDerivAt (fun r => u r x) (laplacian E (u t) x) t
  initial : ∀ f : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
    Tendsto (fun t => ∫ x, u t x * f x ∂μ) (𝓝[>] 0) (𝓝 (f o))

def FundamentalSolution (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] (μ : Measure X) (K : ℝ → X → X → ℝ) : Prop :=
  ProbabilityVolume E μ ∧ ∀ o : X, DeltaSolution E μ o (fun t => K t o)

end
end PolarHeat.Riemann
