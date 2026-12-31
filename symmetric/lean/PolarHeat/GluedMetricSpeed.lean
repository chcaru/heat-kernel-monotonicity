/-
Locally affine metric speed is constant along the entire real line.
-/
import PolarHeat.LocalMetricGeodesic

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace unitInterval

namespace PolarHeat.Riemann
noncomputable section
open Geometry Geometry.IntervalChart Metric

variable {X : Type} [MetricSpace X] {γ η : ℝ → X} {d t : ℝ}

namespace Affine

lemma common_speed {c d e : ℝ}
    (h : ∀ᶠ t in 𝓝 c, dist (γ c) (γ t) = |c-t| * d)
    (k : ∀ᶠ t in 𝓝 c, dist (γ c) (γ t) = |c-t| * e) : d = e := by
  obtain ⟨t,ht,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    ((h.and k).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi c)))).exists
  exact mul_left_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr (show c < t from ht).ne))
    (h₁.symm.trans h₂)

theorem glue (h : ∀ c, ∃ r > (0:ℝ), ∃ d, ∀ s ∈ ball c r, ∀ t ∈ ball c r,
    dist (γ s) (γ t) = |s-t| * d) : ∃ d, Geodesic d γ := by
  choose r hr d hd using h
  have hc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c
    filter_upwards [ball_mem_nhds c (hr c)] with t ht
    exact common_speed (γ:=γ) (c:=t)
      ((eventually_mem_set.mpr (ball_mem_nhds t (hr t))).mono (hd t t (mem_ball_self (hr t))))
      ((eventually_mem_set.mpr (isOpen_ball.mem_nhds ht)).mono (hd c t ht))
  exact ⟨d 0,fun c => ⟨r c,hr c,by rw [hc.apply_eq_of_preconnectedSpace 0 c]; exact hd c⟩⟩

end Affine

end
end PolarHeat.Riemann
