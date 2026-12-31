/-
Every continuous lift of a smooth germ through a tangent isometry is smooth.
-/
import PolarHeat.CoverChartInverse

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace CoverCriterion

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {p : Y → X} (a : TangentIsometry E p)
include a

theorem lift {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace D Z] {z : Z} {f : Z → Y}
    (hc : ContinuousAt f z) (hs : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (p ∘ f) z) :
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f z := by
  obtain ⟨g,hg,he⟩ := inverse a (f z)
  let U := chartAt E (f z)
  let W := chartAt E (p (f z))
  have hu : f z ∈ U.source := mem_chart_source _ _
  have hw : p (f z) ∈ W.source := mem_chart_source _ _
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ W (p (f z)) :=
    contMDiffOn_chart.contMDiffAt (W.open_source.mem_nhds hw)
  have h₂ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (U ∘ f) z := by
    have h₃ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g (W (p (f z))) :=
      contMDiffAt_iff_contDiffAt.mpr hg
    apply (h₃.comp z (h₁.comp z hs)).congr_of_eventuallyEq
    filter_upwards [hc.eventually (U.open_source.mem_nhds hu),
      ((U.continuousAt hu).comp hc).eventually he] with w ht ht'
    change g (W (p (U.symm (U (f w))))) = U (f w) at ht'
    rw [U.left_inv ht] at ht'
    exact ht'.symm
  have h₄ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ U.symm (U (f z)) :=
    contMDiffOn_chart_symm.contMDiffAt (U.open_target.mem_nhds (U.map_source hu))
  apply (h₄.comp z h₂).congr_of_eventuallyEq
  filter_upwards [hc.eventually (U.open_source.mem_nhds hu)] with w ht using (U.left_inv ht).symm

end CoverCriterion

end
end PolarHeat.Riemann
