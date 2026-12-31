/-
The list using a diffeomorphism and a tensor identity, with the restricted data on the actual Riemannian factors.
-/
import PolarHeat.TensorDistanceEquivalence
import PolarHeat.RefineMetricList

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def SmoothPiece : Prop :=
  FlatBlocks.Single X ∨ Round.Joint X ∨ (Irreducible X ∧ InTable E X)

def SmoothListed : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Type) (_ : ∀ i, MetricSpace (Y i))
    (F : ι → Type) (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, InnerProductSpace ℝ (F i))
    (_ : ∀ i, FiniteDimensional ℝ (F i)) (_ : ∀ i, ChartedSpace (F i) (Y i))
    (_ : ∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (e : X ≃ ∀ i, Y i), ProductMetric.Splits (E:=E) (F:=F) e ∧
      ∀ i, Symmetric (F i) (Y i) ∧ SmoothPiece (F i) (Y i)


end
end PolarHeat.Riemann
