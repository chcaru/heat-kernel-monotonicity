/-
The geometric list and finite exceptions, with an interval of increasing temperature at every positive time outside the exceptional set.
-/
import PolarHeat.SingleSourceGlobal
import PolarHeat.UnrestrictedFactors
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

open ProductMetric

theorem source_product (o : X) :
    ForSource E o (fun u => alternative o u (ProductList E X) ∧
      (CoverCriterion.CompactIrreducible E X → ¬ProductList E X → eventualRise o u) ∧
      (∀ t, 0 < t → ¬snapshot o u t →
        ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
          ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ v ∈ Set.Ioo a b, ∃ d : ℝ, 0 < d ∧
            HasDerivAt (u t ∘ γ) d v)) := by
  have s : Symmetric E X := criterion.mpr r
  rw [← propext (products s),s.single]
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨d,h⟩ := IsolatedSymmetry.classification (E:=E) r
  exact ⟨d,fun μ K k => ⟨((h μ K k).2.2 o).1,((h μ K k).2.2 o).2,
    fun _ ht hn => s.bad_at k (o:=o) ht hn⟩⟩

end IsolatedSymmetry

end
end PolarHeat.Riemann
