/-
Theorems 1.1 and 12.1 in the geodesic equation and least-length formulation at a single prescribed pole.
-/
import PolarHeat.LeastLengthAlternative

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {γ : ℝ → X} (s : Symmetric E X)

namespace Affine
open scoped unitInterval

open IsolatedSymmetry
variable {o : X} {u : ℝ → X → ℝ} {P : Prop}

open ProductMetric
include s

theorem global_order (o : X) :
    ForSource E o (fun u => Classification E o u (ProductList E X) ∧
      (CoverCriterion.CompactIrreducible E X → ¬ProductList E X → Fixed E o u)) := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  letI := s.connected
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨a,h⟩ := source_product (IsolatedSymmetry.criterion.mp s) o (E:=E)
  exact ⟨a,fun μ u v k => ⟨(classification s).mpr (h μ u v k).1,
    fun i n => (fixed s).mpr ((h μ u v k).2.1 i n)⟩⟩

end Affine

end
end PolarHeat.Riemann
