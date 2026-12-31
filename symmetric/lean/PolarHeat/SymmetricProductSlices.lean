/-
Symmetry of every given smooth factor follows from the ambient symmetries and tensor splitting.
-/
import PolarHeat.MetricSymmetryTransport
import PolarHeat.SmoothIrreducibleCriterion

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
    [∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i) (fun y : Y i =>
      TangentSpace 𝓘(ℝ,F i) y)]

theorem Splits.symmetric_factors (s : Symmetric E X)
    (p : Splits (E:=E) (F:=F) e) (i : ι) : Symmetric (F i) (Y i) := by
  let P : MetricProduct X Y := ⟨e,(arbitrary (F:=F) e s).mp p⟩
  obtain ⟨Z,d,W,a,b,c,f,u,j,g⟩ := factor s (isolate P i)
  exact IsolatedSymmetry.realization j g

end ProductMetric

end
end PolarHeat.Riemann
