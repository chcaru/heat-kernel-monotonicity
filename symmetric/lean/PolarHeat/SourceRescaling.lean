/-
When a reference measure is scaled by a constant, the point source density scales reciprocally.
-/
import PolarHeat.FundamentalSolution
import PolarHeat.LaplacianLinear
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Bundle Manifold MeasureTheory Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] {α μ : Measure X} {u : ℝ → X → ℝ} {o : X}

theorem DeltaSolution.scale (d : DeltaSolution E α o u) {c : ℝ≥0∞} (h : α = c • μ) :
    DeltaSolution E μ o (fun t x => c.toReal * u t x) where
  continuous := continuousOn_const.mul d.continuous
  twice t ht x := contDiffAt_const.mul (d.twice t ht x)
  equation t ht x := by
    rw [laplacian_smul (d.twice t ht)]
    exact (d.equation t ht x).const_mul c.toReal
  initial f hf := by
    have hu := d.initial f hf
    rw [h] at hu
    simpa only [integral_smul_measure,smul_eq_mul,mul_assoc,integral_const_mul] using hu

end
end PolarHeat.Riemann
