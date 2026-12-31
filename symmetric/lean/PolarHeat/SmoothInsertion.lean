/-
The insertion of a single factor into a smooth splitting is smooth.
-/
import PolarHeat.ProductInsertion

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    {e : X ≃ (∀ i, Y i)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]

variable (p : Splits (E:=E) (F:=F) e)
include p

theorem Splits.insert_smooth (x : X) (i : ι) :
    ContMDiff 𝓘(ℝ,F i) 𝓘(ℝ,E) ∞ (insertAt e x i) := by
  classical
  unfold insertAt
  apply p.backward.comp
  apply components.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact contMDiff_id
  simp only [Function.update_of_ne h]
  exact contMDiff_const

end ProductMetric

end
end PolarHeat.Riemann
