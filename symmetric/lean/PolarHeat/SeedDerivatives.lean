/-
Test the approximate source against continuous-valued differentiated kernel rows.
-/
import PolarHeat.SeedApproximation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable (s : Symmetric E X) {x y z : X} {ε r t : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)

variable [CompactSpace X]

namespace Seed

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → C(X,ℝ)} {z : V}

theorem jet (x : X) (h : DifferentiableAt ℝ F z) (v : V) :
    Tendsto (fun r => fderiv ℝ (avg k x r ∘ F) z v) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun y => F y x) z v)) := by
  let L : C(X,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  change Tendsto _ _ (𝓝 (fderiv ℝ (L ∘ F) z v))
  rw [(L.hasFDerivAt.comp z h.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  refine (tends k x (fderiv ℝ F z v)).congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [((avg k x r).hasFDerivAt.comp z h.hasFDerivAt).fderiv]
  rfl

end Seed
end
end PolarHeat.Riemann
