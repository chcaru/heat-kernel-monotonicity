/-
A single cutoff and neighborhood of poles for a pair of moving normal charts.
-/
import PolarHeat.MovingWindows
import PolarHeat.WindowTrial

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

structure Patch (x : X) (G : E → E → Form E) (F : E → E → X) (Z : E × E → E)
    (r d : ℝ) (χ : E → ℝ) (S : Set E) : Prop where
  moving : Moving E x G F Z r d
  cutoff : Truncation χ
  support : tsupport χ ⊆ ball 0 r
  close : tsupport χ ⊆ ball 0 (d/4)
  domain : IsOpen S
  center : chartAt E x x ∈ S
  window : ∀ p ∈ S, Window E (F p) (G p) (ball 0 r)
  base : ∀ p ∈ S, F p 0 = (chartAt E x).symm p
  small : ∀ p ∈ S, dist (F p 0) x < d/4
  log : ∀ p ∈ S, ∀ y ∈ ball x d, Z (p,chartAt E x y) ∈ ball 0 r ∧
    F p (Z (p,chartAt E x y)) = y ∧ y ∈ (chartAt E x).source

theorem patch [FiniteDimensional ℝ E] (h : Moving E x G F Z r d) :
    ∃ χ S, Patch x G F Z r d χ S := by
  have hp := h.radius
  have hd := h.small
  let ρ := min r (d/4) / 2
  have hρ : 0 < ρ := by unfold ρ;positivity
  let b : ContDiffBump (0:E) := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
  obtain ⟨S,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp h.near
  refine ⟨b,S,h,truncation_bump b,?_,?_,ho,hx,fun _ hp => (hs hp).1,
    fun _ hp => (hs hp).2.1,fun _ hp => (hs hp).2.2.1,fun _ hp => (hs hp).2.2.2⟩
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball ((half_lt_self (lt_min hp (show 0 < d/4 by positivity))).trans_le
      (min_le_left _ _))
  rw [b.tsupport_eq]
  exact closedBall_subset_ball ((half_lt_self (lt_min hp (show 0 < d/4 by positivity))).trans_le
    (min_le_right _ _))
end Moving
end
end PolarHeat.Riemann
