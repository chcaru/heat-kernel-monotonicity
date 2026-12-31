/-
Joint smoothness of the heat evolution along any smooth parametrization, with only continuous initial data.
-/
import PolarHeat.PositiveHeatPath
import PolarHeat.CompactHeatSmooth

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

variable {s t ε : ℝ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → X}

set_option maxHeartbeats 550000 in
theorem smooth_along (hf : Continuous f)
    (hφ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ φ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × V => action μ K f z.1 (φ z.2)) {z | 0 < z.1} := by
  haveI := k.volume.1
  intro z (hz : 0 < z.1)
  let s := z.1/2
  have hs : 0 < s := half_pos hz
  have hp : s < z.1 := half_lt_self hz
  have hd : ContDiff ℝ ∞ (fun v => k.signal s (φ v)) :=
    (show ContDiff ℝ ∞ (ContinuousMap.toLp 2 μ ℝ (E := ℝ)) from
      (ContinuousMap.toLp 2 μ ℝ (E := ℝ)).contDiff).comp
      (contMDiff_iff_contDiff.mp ((k.smooth_rows hs).comp hφ))
  have ht := (k.path_smooth hf).contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hp))
  have he : ContDiffAt ℝ ∞ (fun p : ℝ × V =>
      ⟪k.signal s (φ p.2),ContinuousMap.toLp 2 μ ℝ (k.path f (p.1-s))⟫) z :=
    (hd.contDiffAt.comp z contDiffAt_snd).inner ℝ
      ((ContinuousMap.toLp 2 μ ℝ).contDiff.contDiffAt.comp z
        (ht.comp z (contDiffAt_fst.sub contDiffAt_const)))
  apply ContDiffAt.contDiffWithinAt
  apply he.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with p (h : s < p.1)
  have h₁ := k.action_add hs.le (sub_pos.mpr h).le hf
  rw [add_sub_cancel] at h₁
  rw [h₁,signal,integral_inner,action,if_neg hs.ne',k.path_eq hf (sub_pos.mpr h).le]
  simp_rw [k.section_apply hs]

end HeatKernel

end
end PolarHeat.Riemann
