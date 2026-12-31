/-
Theorem 1.2 for the fundamental solution based at one prescribed point, for every admissible Cartan presentation.
-/
import PolarHeat.SingleSourceGlobal
import PolarHeat.IsometricIrreducible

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

variable [CompactSpace X] [ConnectedSpace X] (r : Reflects X)
include r

open PDE
theorem source_table (i : CoverCriterion.CompactIrreducible E X) (o : X) :
    HasCoordinates E X ∧
    ForSource E o (fun u =>
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        {ι : Type} [Fintype ι] {Q : ι → Factor V} {L : Submodule ℤ V},
        Restricted E X Q L → ∀ c : Cartan Q, alternative o u (c.Listed L) ∧
          (¬c.Listed L → eventualRise o u)) := by
  have s : Symmetric E X := criterion.mpr r
  rw [s.single]
  obtain ⟨a,b,h⟩ := irreducible r i
  refine ⟨a,b,?_⟩
  intro μ K k V _ _ _ ι _ Q L q c
  exact (h μ K k q c).2.2 o

end IsolatedSymmetry

end
end PolarHeat.Riemann
