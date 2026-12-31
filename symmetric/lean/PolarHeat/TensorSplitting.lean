/-
Riemannian product using the product atlas and the sum of the metric tensors, without a distance constraint.
-/
import PolarHeat.ProductTensors

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (e : X ≃ (∀ i, Y i))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]

structure Splits : Prop where
  forward : ContMDiff 𝓘(ℝ,E) (ModelWithCorners.pi fun i => 𝓘(ℝ,F i)) ∞ e
  backward : ContMDiff (ModelWithCorners.pi fun i => 𝓘(ℝ,F i)) 𝓘(ℝ,E) ∞ e.symm
  tensor : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ,E) x),
    ⟪v,w⟫ = ∑ i, ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => e y i) x v,
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => e y i) x w⟫

end ProductMetric

end
end PolarHeat.Riemann
