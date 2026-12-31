/-
The finite product criterion using no restricted root multiplicities.
-/
import PolarHeat.RootRowIndependence

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def RootTable : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (x : X) (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (L : Submodule ℤ V) (k : Dynkin.Shape (restrictedRoots E x A)),
    FlatAxes E x A ∧ (∀ v, v ∈ L ↔ Endpoint E x (A v) x) ∧
      k.Listed L (Nat.card (FundamentalGroup X x))

def RootFactor : Prop :=
  (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (L : Submodule ℤ V) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), FlatBlocks.Standard L ∧ Nonempty (X ≃ᵢ Flat L)) ∨
    Round.Joint X ∨ (CoverCriterion.CompactIrreducible E X ∧ RootTable E X)

def RootList : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Type) (_ : ∀ i, MetricSpace (Y i))
    (F : ι → Type) (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, InnerProductSpace ℝ (F i))
    (_ : ∀ i, FiniteDimensional ℝ (F i)) (_ : ∀ i, ChartedSpace (F i) (Y i))
    (_ : ∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i))
    (_ : ∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i)
      (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (e : X ≃ ∀ i, Y i), Splits (E:=E) (F:=F) e ∧ ∀ i, RootFactor (F i) (Y i)

end ProductMetric
end
end PolarHeat.Riemann
