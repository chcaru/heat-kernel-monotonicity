/-
A smooth family of factor values assembles to a smooth map, including on a noncompact product.
-/
import PolarHeat.SmoothByDistances
import PolarHeat.ProductAssembly

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (P : MetricProduct X Y)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i) (fun y : Y i =>
      TangentSpace 𝓘(ℝ,F i) y)]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {Z : Type}
    [TopologicalSpace Z] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ D H} [ChartedSpace H Z]

theorem assemble_charted (f : Z → (∀ i, Y i))
    (h : ∀ i, ContMDiff I 𝓘(ℝ,F i) ∞ (fun z => f z i)) :
    ContMDiff I 𝓘(ℝ,E) ∞ (P.e.symm ∘ f) := by
  have hc : Continuous f := continuous_pi (fun i => (h i).continuous)
  intro z
  apply detect_charted (((unpack P).comp hc).continuousAt)
  have hb : ∀ᶠ x in 𝓝 (P.e.symm (f z)), ∀ i, ContMDiffAt 𝓘(ℝ,F i) 𝓘(ℝ,ℝ) ∞
      (fun y => dist y (P.e x i) ^ 2 / 2) (f z i) := by
    rw [eventually_all]
    intro i
    have ht := ((continuous_apply i).comp (Walk.project_continuous P)).tendsto (P.e.symm (f z))
    simp only [Function.comp_apply,P.e.apply_symm_apply] at ht
    exact ht.eventually (observe (F:=F i) _)
  filter_upwards [hb] with x hx
  simp only [Function.comp_apply,P.pythagoras,P.e.apply_symm_apply,Finset.sum_div]
  exact ContMDiffAt.sum (fun i _ => (hx i).comp z (h i z))
end ProductMetric

end
end PolarHeat.Riemann
