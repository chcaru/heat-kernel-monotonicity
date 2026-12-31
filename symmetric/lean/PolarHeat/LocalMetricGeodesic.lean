/-
Local affine speed implies continuity and gives minimizing segments on all sufficiently small centered intervals.
-/
import PolarHeat.SprayExpand
import PolarHeat.GeodesicReflection

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace unitInterval

namespace PolarHeat.Riemann
noncomputable section
open Geometry Geometry.IntervalChart Metric

variable {X : Type} [MetricSpace X] {γ η : ℝ → X} {d t : ℝ}

theorem Geodesic.continuous (h : Geodesic d γ) : Continuous γ := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨r,hr,he⟩ := h t
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun s => |s-t| * d) (𝓝 t) (𝓝 (|t-t| * d)) := by
    exact (show ContinuousAt (fun s => |s-t| * d) t by fun_prop)
  rw [sub_self,abs_zero,zero_mul] at hl
  exact hl.congr' (by filter_upwards [ball_mem_nhds t hr] with s hs using
    (he s hs t (mem_ball_self hr)).symm)

theorem Geodesic.windows (h : Geodesic d γ) (c : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Segment (γ ∘ win c r) := by
  obtain ⟨δ,hd,he⟩ := h c
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr u hu v hv
  have hm {a : ℝ} (ha : a ∈ I) : win c r a ∈ ball c δ :=
    (span hr.1 ha).trans_lt hr.2
  simp only [Function.comp_apply,he _ (hm hu) _ (hm hv),
    he _ (hm (by simp : (0:ℝ) ∈ I)) _ (hm (by simp : (1:ℝ) ∈ I)),scale_length hr.1]
  rw [zero_sub,abs_neg,abs_one,one_mul,mul_assoc]

end
end PolarHeat.Riemann
