/-
A uniform quadratic Taylor remainder between any two sufficiently close arguments.
-/
import PolarHeat.ChartComparison

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Quadratic

theorem near {H : E → ℝ} {x : E} (hs : ∀ᶠ q in 𝓝 x, ContDiffAt ℝ ∞ H q) :
    ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball x r, ∀ y ∈ ball x r,
      H y - H z - fderiv ℝ H z (y-z) ≤ C * dist y z ^ 2 := by
  obtain ⟨K,S,hS,hK⟩ := (hs.self_of_nhds.fderiv_right
    (m := 1) (by decide)).exists_lipschitzOnWith
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hs)
  refine ⟨K+1,by positivity,r/4,by positivity,fun z hz y hy => ?_⟩
  have hd : dist y z < r/2 := by
    rw [mem_ball] at hz hy
    linarith [dist_triangle_right y z x]
  have ht (u : E) (hu : u ∈ closedBall z (dist y z)) : u ∈ ball x r := by
    rw [mem_closedBall] at hu
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle u z x]
  have hf (u : E) (hu : u ∈ closedBall z (dist y z)) : DifferentiableAt ℝ H u :=
    (show ContDiffAt ℝ ∞ H u from (hh (ht u hu)).2).differentiableAt (by simp)
  have hb (u : E) (hu : u ∈ closedBall z (dist y z)) :
      ‖fderiv ℝ H u - fderiv ℝ H z‖ ≤ ((K:ℝ)+1) * dist y z := by
    rw [← dist_eq_norm]
    have hz' : z ∈ ball x r := ht z (mem_closedBall_self dist_nonneg)
    exact (hK.dist_le_mul u (hh (ht u hu)).1 z (hh hz').1).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hu dist_nonneg (by positivity))
  have hl := (convex_closedBall z (dist y z)).norm_image_sub_le_of_norm_fderiv_le'
    hf hb (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  rw [← dist_eq_norm y z,Real.norm_eq_abs,mul_assoc,← sq] at hl
  exact (le_abs_self _).trans hl
end Quadratic
end
end PolarHeat.Geometry
