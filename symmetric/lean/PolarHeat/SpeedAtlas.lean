/-
Recover the speed in the central frame from an atlas of local metric speed formulas.
-/
import PolarHeat.ChartForm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

/-- A local formula for the squared metric speed, in charts that are
orthonormal at their centers. Smoothness is needed only near the centers. -/
structure SpeedAtlas (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] where
  form : X → E → Form E
  smooth : ∀ x, ContDiffAt ℝ ∞ (form x) (chartAt E x x)
  center : ∀ x, form x (chartAt E x x) = innerSL ℝ
  symmetric : ∀ x, ∀ᶠ u in 𝓝 (chartAt E x x), ∀ v w, form x u v w = form x u w v
  speed : ∀ x, ∀ᶠ u in 𝓝 (chartAt E x x), ∀ (a : ℝ → E) (v : E),
    a 0 = u → HasDerivAt a v 0 →
    Tendsto (fun t => dist ((chartAt E x).symm u) ((chartAt E x).symm (a t)) ^ 2 / t^2)
      (𝓝[≠] 0) (𝓝 (form x u v v))

namespace SpeedAtlas
variable (h : SpeedAtlas E X)
include h

omit [FiniteDimensional ℝ E] in
theorem at_center {x : X} {c : ℝ → X} {v : E} (hc : c 0 = x) (hu : ContinuousAt c 0)
    (hd : HasDerivAt (chartAt E x ∘ c) v 0) :
    Tendsto (fun t => dist x (c t)^2 / t^2) (𝓝[≠] 0) (𝓝 (‖v‖^2)) := by
  have ha := (h.speed x).self_of_nhds _ _ (congrArg (chartAt E x) hc) hd
  rw [h.center,innerSL_apply_apply,real_inner_self_eq_norm_sq] at ha
  refine ha.congr' ?_
  have hs := (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  rw [← hc] at hs
  filter_upwards [(hu.eventually hs).filter_mono nhdsWithin_le_nhds] with t ht
  rw [hc] at ht
  rw [Function.comp_apply,(chartAt E x).left_inv (mem_chart_source E _),
    (chartAt E x).left_inv ht]
end SpeedAtlas
end
end PolarHeat.Riemann
