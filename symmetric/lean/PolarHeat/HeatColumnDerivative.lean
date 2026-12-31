/-
Weak time derivative of a heat column against a twice continuously differentiable test function.
-/
import PolarHeat.CompactPositivity
import PolarHeat.BalancedHeatPair

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real
namespace HeatKernel
include k

set_option maxHeartbeats 600000 in
theorem column_derivative (hf : Twice E f) {t : ℝ} (ht : 0 < t) (p : X) :
    HasDerivAt (fun s => ∫ y, K s y p * f y ∂μ)
      (∫ y, K t y p * laplacian E f y ∂μ) t := by
  haveI := k.volume.1
  have hc := hf.smooth.continuous
  obtain ⟨B,hB,hb⟩ := Walk.bounded hc
  have hu := (k.trial p).twice t ht
  obtain ⟨C,hc'⟩ := (k.shifted (half_pos ht) p).after_slice (show 0 < t/4 by positivity)
  rw [k.volume.green hu hf]
  let F (s : ℝ) (y : X) := K s y p * f y
  let D (s : ℝ) (y : X) := f y * laplacian E (fun z => K s z p) y
  have ha : Set.Ioi (t/4+t/2) ∈ 𝓝 t := lt_mem_nhds (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => B*C) ha ?_ (Walk.int ((k.column ht p).mul hc) μ)
    (hc.mul hu.continuous_laplacian).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs using ((k.column hs p).mul hc).aestronglyMeasurable
  · filter_upwards with y s (hs : t/4+t/2 < s)
    have hl := (hc' (s-t/2) (by linarith) y).2
    simp only [sub_add_cancel] at hl
    unfold D
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hb y) hl (abs_nonneg _) hB.le
  filter_upwards with y s (hs : t/4+t/2 < s)
  unfold D
  rw [mul_comm]
  have hs' : 0 < s := by linarith
  simpa [F] using! ((k.trial p).equation s hs' y).mul_const (f y)

end HeatKernel

end
end PolarHeat.Riemann
