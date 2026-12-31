/-
The arbitrary torus theorem in the integer coordinate models, including strictness and both fixed-rise statements.
-/
import PolarHeat.FlatSingleCoordinates
import PolarHeat.TensorClassification

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open FlatBlocks

theorem torus (s : Symmetric E X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : X ≃ᵢ Flat L) :
    ForHeat E X (fun K => Equivalent K (StandardSum L) ∧
      (¬StandardSum L → {t | Good K t}.Finite ∧ FixedRise K) ∧
      ∀ o : X, PoleClaim K o (StandardSum L) ∧ (¬StandardSum L → LateRiseAt K o)) := by
  rw [← propext (FlatBlocks.sum (L:=L))]
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨h,g⟩ := (torus_all L).2 s e
  exact ⟨h,fun μ K k => ⟨(g μ K k).1,(g μ K k).2,fun o => s.torus_at k o e⟩⟩

end ProductMetric

end
end PolarHeat.Riemann
