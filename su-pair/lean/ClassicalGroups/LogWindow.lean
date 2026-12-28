/-
A common logarithmic window for the spectral and winding comparisons.
-/
import ClassicalGroups.EnergyFloor

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def window (n : ℕ) := log (n:ℝ) + 20
def threshold := 10000*exp 20

theorem grows : Tendsto window atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => log (n:ℝ)) (fun i => ?_)
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  unfold window;linarith

theorem window_exp (hn : 0 < n) : exp (window n) = n*exp 20 := by
  rw [window,exp_add,exp_log (by positivity : (0:ℝ) < n)]

theorem slow :
    ∀ᶠ n : ℕ in atTop, window n ^ 2 ≤ n := by
  filter_upwards [grows.eventually (eventually_gt_atTop (6*exp 20)),eventually_gt_atTop 0]
    with n he hn
  have hp : 0 < window n := lt_trans (by positivity) he
  have hx := pow_div_factorial_le_exp (window n) hp.le 3
  rw [window_exp hn] at hx
  norm_num at hx
  apply le_of_mul_le_mul_right _ (exp_pos 20)
  linarith [mul_lt_mul_of_pos_right he (sq_pos_of_pos hp)]

theorem big_mass (hn : (10000:ℝ)*exp threshold ≤ n) (hp : 0 < n) {u : ℝ}
    (hu : 1 ≤ u) (hw : u ≤ window n) :
    128*(3*π^2) < n*u^2*exp (-u) := by
  have hπ : π^2 ≤ 16 := by nlinarith [pi_pos,pi_lt_four]
  rw [exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
  by_cases h : u ≤ threshold
  · have he := exp_le_exp.mpr h
    have ha : (1:ℝ) ≤ u^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hπ (exp_pos u).le,
      mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ n by positivity),exp_pos u]
  have hb := exp_le_exp.mpr hw
  rw [window_exp hp] at hb
  have hc : 10000*exp 20 < u := lt_of_not_ge h
  have h1 : 10000*exp 20 ≤ u^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hπ (exp_pos u).le,
    mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ n),exp_pos u]

theorem tilt_small (hn : 0 < n) (h : window n ^ 2 ≤ n)
    (ht : 0 < t) (hu : n*t ≤ window n) : exp (-2*(π^2/t))*n ≤ 1/8 := by
  have hn' : (0:ℝ) < n := by positivity
  have hw : 0 < window n := lt_of_lt_of_le (by positivity) hu
  have hx : window n * t ≤ 1 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith [mul_le_mul_of_nonneg_right hu hw.le]
  have hy : window n ≤ 2*(π^2/t) := by
    rw [← mul_div_assoc,le_div_iff₀ ht]
    nlinarith [pi_gt_three]
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  have he := exp_le_exp.mpr hy
  rw [window_exp hn] at he
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 20) hn'.le]
end
end HeatKernel.FirstFoot.Moves
