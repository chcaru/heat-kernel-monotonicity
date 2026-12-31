/-
A tensor decomposition into a Euclidean space and simply connected irreducible compact symmetric spaces, indexed by any finite type.
-/
import PolarHeat.UniversalFactorMetric

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace DeRham

def Product : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (j : ι) (Y : ι → Type) (_ : ∀ i, MetricSpace (Y i))
    (F : ι → Type) (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, InnerProductSpace ℝ (F i))
    (_ : ∀ i, FiniteDimensional ℝ (F i)) (_ : ∀ i, ChartedSpace (F i) (Y i))
    (_ : ∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i))
    (_ : ∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i)
      (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (e : X ≃ ∀ i, Y i), ProductMetric.Splits (E:=E) (F:=F) e ∧
      (∀ x y, dist x y ^ 2 = ∑ i, dist (e x i) (e y i) ^ 2) ∧
      (∀ i, SimplyConnectedSpace (Y i)) ∧ Euclidean (F j) (Y j) ∧
      ∀ i, i ≠ j → Nontrivial (Y i) ∧ Symmetric (F i) (Y i) ∧
        ¬ ProductMetric.SmoothSplit (F i) (Y i)

end DeRham

end
end PolarHeat.Riemann
