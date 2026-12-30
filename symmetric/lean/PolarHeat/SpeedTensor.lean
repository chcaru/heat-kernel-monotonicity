/-
The locally specified metric speeds yield a smooth Riemannian tensor in the intrinsic charts.
-/
import PolarHeat.SpeedOverlap

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]
namespace SpeedAtlas
variable (h : SpeedAtlas E X)

set_option maxHeartbeats 600000 in
def metricTensor (h : SpeedAtlas E X) :
    ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x) where
  inner _ := (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ)
  symm _ _ _ := real_inner_comm _ _
  pos _ _ hv := real_inner_self_pos.2 hv
  isVonNBounded _ := (riemannianMetricVectorSpace E).isVonNBounded 0
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hx := (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
    have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) x :=
      contMDiffOn_chart.contMDiffAt hx
    refine ((h.smooth x).contMDiffAt.comp x he).congr_of_eventuallyEq ?_
    filter_upwards [hx,h.metric x] with z hz hm
    ext v w
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,
      Trivialization.linearMapAt_apply,hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet,hz]
    have ht := (hm v w).symm
    simp only [Trivialization.symmL_apply,TangentBundle.trivializationAt_baseSet,hz] at ht
    exact ht

abbrev tensor (h : SpeedAtlas E X) : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x) :=
  ⟨h.metricTensor.toRiemannianMetric⟩

omit [FiniteDimensional ℝ E]
lemma smooth_tensor (h : SpeedAtlas E X) :
    letI := h.tensor
    IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x) := by
  letI := h.tensor
  exact ⟨h.metricTensor.inner,h.metricTensor.contMDiff,fun _ _ _ => rfl⟩

lemma continuous_tensor (h : SpeedAtlas E X) :
    letI := h.tensor
    IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ,E) x) := by
  letI := h.tensor
  exact ⟨h.metricTensor.inner,h.metricTensor.contMDiff.continuous,fun _ _ _ => rfl⟩
end SpeedAtlas
end
end PolarHeat.Riemann
