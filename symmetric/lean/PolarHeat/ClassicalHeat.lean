/-
The classical heat equation and its integral kernel for continuous initial data.
-/
import PolarHeat.LaplacianLinear

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- A classical solution, continuous up to its initial value. The
equation uses the nonpositive sign convention for the Laplacian. -/
structure Solution (u : ℝ → X → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Set.Ici (0:ℝ) ×ˢ Set.univ)
  twice : ∀ t, 0 < t → Twice E (u t)
  equation : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => u s x) (laplacian E (u t) x) t

/-- Values at time zero are prescribed by the initial function.
The values at negative times play no role. -/
def action [MeasurableSpace X] (μ : Measure X) (K : ℝ → X → X → ℝ) (f : X → ℝ)
    (t : ℝ) (x : X) : ℝ := if t = 0 then f x else ∫ y, K t x y * f y ∂μ

/-- Continuous integral kernel of the solution operator for all
continuous Cauchy data, relative to Riemannian probability volume. -/
structure HeatKernel [MeasurableSpace X] (μ : Measure X) (K : ℝ → X → X → ℝ) : Prop where
  volume : ProbabilityVolume E μ
  continuous : ∀ t, 0 < t → Continuous (Function.uncurry (K t))
  solves : ∀ f : X → ℝ, Continuous f → Solution E (action μ K f)

variable {E} {u v : ℝ → X → ℝ}

theorem Solution.sub (hu : Solution E u) (hv : Solution E v) :
    Solution E (fun t x => u t x - v t x) where
  continuous := hu.continuous.sub hv.continuous
  twice t ht := (hu.twice t ht).sub (hv.twice t ht)
  equation t ht x := by
    rw [laplacian_sub (hu.twice t ht) (hv.twice t ht)]
    exact (hu.equation t ht x).sub (hv.equation t ht x)

lemma constant (c : ℝ) : Solution E (X := X) (fun _ _ => c) where
  continuous := continuousOn_const
  twice _ _ _ := contDiffAt_const
  equation t _ x := by rw [laplacian_const]; exact hasDerivAt_const _ _

end
end PolarHeat.Riemann
