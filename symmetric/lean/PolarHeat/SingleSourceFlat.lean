/-
Theorem 1.3 from the point-source heat equation on any Riemannian realization of the quotient.
-/
import PolarHeat.SingleSourceGlobal
import PolarHeat.IsometricTorus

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

theorem source_torus {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : X ≃ᵢ Flat L) (o : X) :
    ForSource E o (fun u => alternative o u (StandardSum L) ∧
      (¬StandardSum L → eventualRise o u)) := by
  obtain ⟨a,b,s⟩ := (torus_all L).1
  rw [(realization (E:=E) e s).single]
  obtain ⟨d,h⟩ := torus (E:=E) e
  exact ⟨d,fun μ K k => (h μ K k).2.2 o⟩

end IsolatedSymmetry

end
end PolarHeat.Riemann
