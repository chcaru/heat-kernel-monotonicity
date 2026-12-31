/-
A nontrivial Riemannian product decomposition. No symmetry, connectedness or compactness hypotheses on the proposed factors.
-/
import PolarHeat.ArbitraryTensorCriterion
import PolarHeat.SymmetricMetricFactor
import PolarHeat.BinaryMetricFamily

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def SmoothSplit : Prop :=
  ∃ (Y : Fin 2 → Type) (_ : ∀ i, MetricSpace (Y i)) (_ : ∀ i, Nontrivial (Y i))
    (F : Fin 2 → Type) (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, InnerProductSpace ℝ (F i))
    (_ : ∀ i, FiniteDimensional ℝ (F i)) (_ : ∀ i, ChartedSpace (F i) (Y i))
    (_ : ∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i))
    (_ : ∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i)
      (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (e : X ≃ ∀ i, Y i), Splits (E:=E) (F:=F) e

end ProductMetric

end
end PolarHeat.Riemann
