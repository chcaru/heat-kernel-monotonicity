/-
At the base point the preferred chart and its inverse identify tangent vectors with model vectors.
-/
import PolarHeat.IntrinsicLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]


lemma chart_differential (x : X) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) x = ContinuousLinearMap.id ℝ E := by
  have he := mem_chart_source E x
  have hi : (chartAt E x) ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)] id := by
    filter_upwards [(chartAt E x).open_target.mem_nhds ((chartAt E x).map_source he)] with z hz
    exact (chartAt E x).right_inv hz
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) x := by
    rw [mdifferentiableAt_iff]
    refine ⟨(chartAt E x).continuousAt he,?_⟩
    exact (differentiableAt_id.congr_of_eventuallyEq hi).differentiableWithinAt
  rw [mfderiv,if_pos hd,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  exact (hi.fderiv_eq (𝕜 := ℝ)).trans (fderiv_id ..)


lemma inverse_chart_differential (x : X) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm (chartAt E x x) =
      ContinuousLinearMap.id ℝ E := by
  have he := mem_chart_source E x
  have ht := (chartAt E x).map_source he
  have hi : (chartAt E x) ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)] id := by
    filter_upwards [(chartAt E x).open_target.mem_nhds ht] with z hz
    exact (chartAt E x).right_inv hz
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm (chartAt E x x) := by
    rw [mdifferentiableAt_iff]
    refine ⟨(chartAt E x).symm.continuousAt ht,?_⟩
    rw [writtenInExtChartAt,(chartAt E x).left_inv he]
    exact (differentiableAt_id.congr_of_eventuallyEq hi).differentiableWithinAt
  rw [mfderiv,if_pos hd,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ,
    writtenInExtChartAt,(chartAt E x).left_inv he]
  exact (hi.fderiv_eq (𝕜 := ℝ)).trans (fderiv_id ..)

end
end PolarHeat.Riemann
