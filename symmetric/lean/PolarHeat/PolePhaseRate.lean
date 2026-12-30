/-
Use a bounded global extension of the half-phase derivative, continuous near the pole.
-/
import PolarHeat.PoleMainBound

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

open Real
def phaseRate (x : X) (Z : E × E → E) (d : ℝ) (a v : E) : X → ℝ :=
  (closedBall x (d/2)).indicator (fun y => speed Z a v (chartAt E x y))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma rate_near (ha : a ∈ S) (v : E) (hy : y ∈ ball x (d/2)) :
    ContinuousAt (phaseRate x Z d a v) y := by
  have hs := (b.log a ha y (ball_subset_ball (half_lt_self b.moving.small).le hy)).2.2
  have h : ContinuousAt (fun z => speed Z a v (chartAt E x z)) y :=
    (speed_smooth b.moving.log a v).continuous.continuousAt.comp
      ((chartAt E x).continuousAt hs)
  apply h.congr
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  rw [phaseRate,Set.indicator_of_mem (ball_subset_closedBall hz)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem rate_bound [CompactSpace X] (ha : a ∈ S) (v : E) :
    ∃ C ≥ (0:ℝ), ∀ y, |phaseRate x Z d a v y| ≤ C := by
  have hi : ContinuousOn (fun y => speed Z a v (chartAt E x y)) (closedBall x (d/2)) := by
    intro y hy
    have hs := (b.log a ha y (closedBall_subset_ball (half_lt_self b.moving.small) hy)).2.2
    exact ((speed_smooth b.moving.log a v).continuous.continuousAt.comp
      ((chartAt E x).continuousAt hs)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hi
  refine ⟨|C|,abs_nonneg _,fun y => ?_⟩
  unfold phaseRate
  by_cases hy : y ∈ closedBall x (d/2)
  · rw [Set.indicator_of_mem hy]
    exact (hC y hy).trans (le_abs_self _)
  rw [Set.indicator_of_notMem hy,abs_zero]
  exact abs_nonneg _
end Patch
end Moving
end
end PolarHeat.Riemann
