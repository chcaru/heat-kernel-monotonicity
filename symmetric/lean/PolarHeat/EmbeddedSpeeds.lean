/-
An extrinsic embedding with charts normalized at their centers supplies the tensor of the induced Riemannian metric.
-/
import PolarHeat.ChordMetric

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

structure Normalized (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] (b : X → H) where
  chord : Isometry b
  c : X → E → H
  smooth : ∀ x, ContDiff ℝ ∞ (c x)
  chart : ∀ x, b ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)] c x
  center : ∀ x v w, ⟪fderiv ℝ (c x) (chartAt E x x) v,fderiv ℝ (c x) (chartAt E x x) w⟫ = ⟪v,w⟫

variable {b : X → H}

def speeds (h : Normalized E b) : SpeedAtlas E X where
  form x := gram (h.c x)
  smooth x := (gram_smooth (h.smooth x)).contDiffAt
  center x := by ext v w;exact h.center x v w
  symmetric x := Eventually.of_forall fun _ _ _ => real_inner_comm _ _
  speed x := by
    filter_upwards [(h.chart x).eventuallyEq_nhds] with u hu
    intro a v ha hd
    subst u
    refine (chord_limit (h.smooth x) hd).congr' ?_
    filter_upwards [(hd.continuousAt.eventually hu).filter_mono nhdsWithin_le_nhds] with t ht
    rw [← h.chord.dist_eq,← hu.eq_of_nhds,← ht]
    rfl

end ChordAtlas
end
end PolarHeat.Riemann
