/-
The full list with curvature roots and returning initial vectors, on arbitrary finite smooth Riemannian products.
-/
import PolarHeat.CurvatureCriterion
import PolarHeat.ClassicalProductList

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def CurvatureTable : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (ι : Type) (_ : Fintype ι)
    (Q : ι → PDE.Factor V) (L : Submodule ℤ V)
    (x : X) (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) (c : Cartan Q),
    CurvatureData E x A Q L ∧ c.Listed L

def CurvatureFactor : Prop :=
  (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (L : Submodule ℤ V) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), FlatBlocks.Standard L ∧ Nonempty (X ≃ᵢ Flat L)) ∨
    Round.Joint X ∨ (CoverCriterion.CompactIrreducible E X ∧ CurvatureTable E X)

def CurvatureList : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Type) (_ : ∀ i, MetricSpace (Y i))
    (F : ι → Type) (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, InnerProductSpace ℝ (F i))
    (_ : ∀ i, FiniteDimensional ℝ (F i)) (_ : ∀ i, ChartedSpace (F i) (Y i))
    (_ : ∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i))
    (_ : ∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i)
      (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (e : X ≃ ∀ i, Y i), Splits (E:=E) (F:=F) e ∧ ∀ i, CurvatureFactor (F i) (Y i)

end ProductMetric
end
end PolarHeat.Riemann
