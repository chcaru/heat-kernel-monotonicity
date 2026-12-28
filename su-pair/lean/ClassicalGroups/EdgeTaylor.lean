/-
Real derivative bounds in a shrinking neighborhood of the central endpoint.
-/
import ClassicalGroups.LayerCoefficients

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
theorem control_change (hx : 0 ≤ x)
    (hd : ∀ y ∈ Set.Icc 0 x, HasDerivAt f (g y) y)
    (hb : ∀ y ∈ Set.Icc 0 x, |g y| ≤ B) : |f x - f 0| ≤ B*x := by
  rcases hx.eq_or_lt with he|hl
  · simp [← he]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hl
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Set.Ioo_subset_Icc_self hy))
  rw [sub_zero,eq_div_iff hl.ne'] at he
  rw [← he,abs_mul,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right (hb z (Set.Ioo_subset_Icc_self hz)) hx

theorem analytic_iter {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (k : ℕ) :
    AnalyticAt ℝ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem step (hf : AnalyticAt ℝ f x) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (analytic_iter hf k).differentiableAt.hasDerivAt

theorem small_abs (hx : x ∈ Set.Icc (0:ℝ) (1/64)) : |x| ≤ 1/64 := by
  rw [abs_of_nonneg hx.1]
  exact hx.2

theorem small_open (hx : x ∈ Set.Icc (0:ℝ) (1/64)) : |x| < 1/32 := by
  linarith [small_abs hx]

theorem fourth_bound :
    ∃ B > (0:ℝ), ∀ x ∈ Set.Icc (0:ℝ) (1/64), |iteratedDeriv 4 sine x| ≤ B := by
  have hc : ContinuousOn (iteratedDeriv 4 sine) (Set.Icc (0:ℝ) (1/64)) :=
    fun x hx => (analytic_iter (sine_reg (by linarith [small_abs hx])) 4).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 1,by positivity,fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM x hx).trans (le_max_left _ _)

theorem sine_estimates (hB : 0 < B)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) (1/64), |iteratedDeriv 4 sine x| ≤ B)
    (hd : D ∈ Set.Icc (0:ℝ) (1/64)) :
    |iteratedDeriv 3 sine D| ≤ B*D ∧ |iteratedDeriv 2 sine D-π^2/3| ≤ B*D^2 := by
  have hs (x : ℝ) (hx : x ∈ Set.Icc 0 D) :=
    sine_reg (D := x) (by linarith [small_abs (Set.Icc_subset_Icc_right hd.2 hx)])
  have ht (x : ℝ) (hx : x ∈ Set.Icc 0 D) : |iteratedDeriv 3 sine x| ≤ B*x := by
    have hm : Set.Icc 0 x ⊆ Set.Icc 0 D := Set.Icc_subset_Icc_right hx.2
    have h := control_change hx.1 (fun y hy => step (hs y (hm hy)) 3)
      (fun y hy => hb y (Set.Icc_subset_Icc_right hd.2 (hm hy)))
    rwa [sine_third,sub_zero] at h
  refine ⟨ht D ⟨hd.1,le_rfl⟩,?_⟩
  have h := control_change hd.1 (fun y hy => step (hs y hy) 2)
    (fun y hy => (ht y hy).trans (mul_le_mul_of_nonneg_left hy.2 hB.le))
  rwa [sine_second,mul_assoc,← sq] at h
end
end HeatKernel.FirstFoot.Layer
