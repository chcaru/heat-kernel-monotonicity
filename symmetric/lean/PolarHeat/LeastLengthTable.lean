/-
Theorem 1.2 using the actual geodesic equation for all root coordinates and central quotients.
-/
import PolarHeat.LeastLengthGlobal
import PolarHeat.SingleSourceTable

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

open PDE

theorem table_order (i : CoverCriterion.CompactIrreducible E X) (o : X) :
    HasCoordinates E X ∧
    ForSource E o (fun u =>
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        {ι : Type} [Fintype ι] {Q : ι → Factor V} {L : Submodule ℤ V},
        Restricted E X Q L → ∀ c : Cartan Q, Classification E o u (c.Listed L) ∧
          (¬c.Listed L → Fixed E o u)) := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  letI := s.connected
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨a,b,h⟩ := source_table (IsolatedSymmetry.criterion.mp s) i o
  refine ⟨a,b,?_⟩
  intro μ u v k V _ _ _ ι _ Q L q c
  obtain ⟨hg,hf⟩ := h μ u v k q c
  exact ⟨(classification s).mpr hg,fun n => (fixed s).mpr (hf n)⟩

end Affine

end
end PolarHeat.Riemann
