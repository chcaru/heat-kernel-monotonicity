/-
Theorem 1.2 with a smooth covering and every choice of restricted data.
-/
import PolarHeat.IsometricClassification
import PolarHeat.PoleAlternatives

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
theorem irreducible (i : CoverCriterion.CompactIrreducible E X) :
    HasCoordinates E X ∧
    ForHeat E X (fun K =>
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        {ι : Type} [Fintype ι] {Q : ι → Factor V} {L : Submodule ℤ V},
        Restricted E X Q L → ∀ c : Cartan Q, Equivalent K (c.Listed L) ∧
          (¬c.Listed L → {t | Good K t}.Finite ∧ FixedRise K) ∧
          ∀ o : X, PoleClaim K o (c.Listed L) ∧ (¬c.Listed L → LateRiseAt K o)) := by
  have s : Symmetric E X := criterion.mpr r
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨a,b,f⟩ := manifold_classification.2.1 s ((CoverCriterion.irreducible s).mpr i)
  refine ⟨a,b,?_⟩
  intro μ K k V _ _ _ ι _ Q L q c
  exact ⟨(f μ K k q c).1,(f μ K k q c).2,fun o => q.pole s k o c⟩

end IsolatedSymmetry

end
end PolarHeat.Riemann
