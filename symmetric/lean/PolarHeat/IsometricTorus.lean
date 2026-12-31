/-
Every Riemannian realization of the lattice quotient is admissible without separate assumptions on its topology or symmetries.
-/
import PolarHeat.MetricSymmetryTransport
import PolarHeat.TensorTorus

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open FlatBlocks

theorem torus {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : X ≃ᵢ Flat L) :
    ForHeat E X (fun K => Equivalent K (StandardSum L) ∧
      (¬StandardSum L → {t | Good K t}.Finite ∧ FixedRise K) ∧
      ∀ o : X, PoleClaim K o (StandardSum L) ∧ (¬StandardSum L → LateRiseAt K o)) := by
  obtain ⟨a,b,s⟩ := (torus_all L).1
  exact ProductMetric.torus (realization (E:=E) e s) e

end IsolatedSymmetry

end
end PolarHeat.Riemann
