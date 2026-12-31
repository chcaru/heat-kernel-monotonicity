/-
Compact-type irreducibility stated by a smooth simply connected Riemannian cover with no smooth product decomposition.
-/
import PolarHeat.CompactUniversalSymmetry
import PolarHeat.RiemannianSplitCriterion

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace CoverCriterion

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def CompactIrreducible : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : SimplyConnectedSpace Y)
    (_ : Nontrivial Y) (_ : ChartedSpace E Y) (_ : IsManifold 𝓘(ℝ,E) ∞ Y)
    (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
    (_ : IsRiemannianManifold 𝓘(ℝ,E) Y)
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
    (p : Y → X), Function.Surjective p ∧ IsCoveringMap p ∧ TangentIsometry E p ∧
      ¬ ProductMetric.SmoothSplit E Y

end CoverCriterion

end
end PolarHeat.Riemann
