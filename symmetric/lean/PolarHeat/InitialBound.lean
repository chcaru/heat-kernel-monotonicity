/-
Uniform short-time upper bound on a compact chamber. The Gaussian
at zero contributes with the desired sign. Every other image is
separated from the chamber by the same positive distance.
-/
import PolarHeat.FlowMaximum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Gaussian
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L : Submodule ℤ V} [DiscreteTopology L] {s d R : ℝ} {v x : V}

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
lemma separated (hx : ‖x‖ ^ 2 ≤ d) {z : V} (hz : 2 * d ≤ ‖z‖ ^ 2) :
    d / 8 ≤ ‖x - z‖ ^ 2 := by
  have he := norm_le_norm_add_norm_sub x z
  have hle := pow_le_pow_left₀ (norm_nonneg _) he 2
  nlinarith [sq_nonneg (‖x‖ - 2 * ‖x - z‖), sq_nonneg ‖x - z‖]

lemma initial_flow (hs : 2 ≤ s) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ R) (h : 0 ≤ ⟪x,v⟫)
    (hg : ∀ z ∈ L, z ≠ 0 → d ≤ ‖x - z‖ ^ 2) :
    flow L s v x ≤ exp (-(d/2) * s) * ∑' z : L, major 1 R 1 (z : V) := by
  rw [← tsum_mul_left]
  refine (sumA L (by linarith : 0 < s) hv x).tsum_le_tsum ?_
    ((major_sum L zero_lt_one R 1).mul_left _)
  intro z
  by_cases e : (z : V) = 0
  · rw [e, sub_zero, A]
    have hm : 0 ≤ major 1 R 1 (0 : V) := by
      have hR := (norm_nonneg _).trans hx
      unfold major envelope bell
      positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (exp_pos _).le).trans
      (mul_nonneg (exp_pos _).le hm)
  have hp := hg _ z.2 e
  let w := x - z
  have he : A s v w = exp (-(s / 2) * ‖w‖ ^ 2) * A (s / 2) v w := by
    unfold A bell
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  rw [he]
  refine le_trans (b := exp (-(s / 2) * ‖w‖ ^ 2) * ‖A (s / 2) v w‖)
    (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le) ?_
  have hb := boundA zero_lt_one (by linarith : 1 ≤ s/2) hx hv (z : V)
  refine mul_le_mul (exp_le_exp.mpr ?_) hb (norm_nonneg _) (exp_pos _).le
  unfold w
  nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ s)]

lemma uniform_decay {K D : Set V} (hd : 0 < d) (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (hD : ∀ v ∈ D, ‖v‖ ≤ 1) (h : ∀ x ∈ K, ∀ v ∈ D, 0 ≤ ⟪x,v⟫)
    (hg : ∀ x ∈ K, ∀ z ∈ L, z ≠ 0 → d ≤ ‖x - z‖ ^ 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ v ∈ D, ∀ x ∈ K, tilted L t v x < ε := by
  let k := Module.finrank ℝ V + 2
  let M := ∑' z : L, major 1 R 1 (z : V)
  have ht : Tendsto (fun s : ℝ => s ^ k * exp (-(d/2) * s) * M) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) _ (half_pos hd)).mul_const M
  filter_upwards [ht.eventually_lt_const he, eventually_ge_atTop (2 : ℝ)] with t ht h2 v hv x hx
  refine lt_of_le_of_lt ?_ ht
  unfold tilted
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (initial_flow h2 (hD v hv) (hR x hx) (h x hx v hv) (hg x hx))
    (pow_nonneg (by linarith : 0 ≤ t) _)
end
end PolarHeat.Gaussian
