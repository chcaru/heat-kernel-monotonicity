/-
Smoothness of a normally converging series of entire functions.
On a smaller ball Schwarz's lemma gives a summable majorant for
the Fréchet derivatives. Iterate, also for operator-valued series.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Schwarz

open Metric Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ι → E → F} {x : E} {r : ℝ} {w : ι → ℝ}

omit [CompleteSpace F] in
theorem smaller_bound (hf : ∀ i, Differentiable ℂ (f i))
    (hr : 0 < r) (hb : ∀ i, ∀ y ∈ ball x r, ‖f i y‖ ≤ w i) :
    ∀ i, ∀ y ∈ ball x (r/2), ‖fderiv ℂ (f i) y‖ ≤ (w i + w i) / (r/2) := by
  intro i y hy
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hf i).differentiableOn _ (half_pos hr)
  intro z hz
  have h : z ∈ ball x r := mem_ball.mpr (by
    linarith [dist_triangle z y x,mem_ball.mp hy,mem_ball.mp hz])
  have hy' : y ∈ ball x r := mem_ball.mpr ((mem_ball.mp hy).trans (half_lt_self hr))
  rw [mem_closedBall,dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hb i z h) (hb i y hy'))

theorem normal_sum (hf : ∀ i, ContDiff ℂ ∞ (f i)) (hr : 0 < r) (hw : Summable w)
    (hb : ∀ i, ∀ y ∈ ball x r, ‖f i y‖ ≤ w i) (k : ℕ) :
    ContDiffAt ℂ k (fun y => ∑' i, f i y) x := by
  induction k generalizing F r w with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,ball_mem_nhds x hr,
      continuousOn_tsum (fun i => (hf i).continuous.continuousOn) hw hb⟩
  | succ k ih =>
    have hd : ∀ i, Differentiable ℂ (f i) := fun i => (hf i).differentiable (by simp)
    have hdb := smaller_bound hd hr hb
    have hds := (hw.add hw).div_const (r/2)
    have hs : Summable fun i => f i x :=
      .of_norm_bounded hw (fun i => hb i x (mem_ball_self hr))
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => ∑' i, fderiv ℂ (f i) y,
      ⟨ball x (r/2),ball_mem_nhds x (half_pos hr),?_⟩,?_⟩
    · intro y hy
      exact hasFDerivAt_tsum_of_isPreconnected hds isOpen_ball
        (convex_ball x (r/2)).isPreconnected (fun i z _ => (hd i z).hasFDerivAt)
        hdb (mem_ball_self (half_pos hr)) hs hy
    · exact ih (fun i => (hf i).fderiv_right (by simp)) (half_pos hr) hds hdb

end
end HeatKernel.FirstFoot.MatrixHeat
