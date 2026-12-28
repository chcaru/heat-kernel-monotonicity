/-
Uniform bounds for the one-row Gaussian determinant, with both nearest lifts retained at the half shift.
-/
import ClassicalGroups.ClassWeights

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {b : ℝ}

theorem theta (hb : 0 < b) (x : ℝ) : HasSum (fun k : ℤ => g b (k+x)) (H 1 b x) := by
  have h := (Equiv.hasSum_iff (Equiv.funUnique (Fin 1) ℤ).symm).mpr (mass_sum 1 hb x)
  refine h.congr_fun fun k => ?_
  simp [mass,Q,coord,volume,Matrix.vandermonde_apply,g,y]

theorem Factors.monotone (F : Factors n t) {x y : ℝ} (h : P x ≤ P y) :
    L n t y ≤ L n t x := by
  rw [← sub_le_sub_iff_right (L n t 0)]
  refine le_of_tendsto_of_tendsto (F.limit y) (F.limit x) ?_
  filter_upwards with k
  exact sum_le_sum fun i _ => log_le_log (unit_pos (F.in_range i) y)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h (F.in_range i).1.le) _)

theorem theta_extrema (hb : 0 < b) (x : ℝ) :
    H 1 b (1/2) ≤ H 1 b x ∧ H 1 b x ≤ H 1 b 0 := by
  obtain ⟨F⟩ := factors (show 0 < 1 by decide) hb
  rw [H_eq hb,H_eq hb _ x,H_eq hb _ 0,exp_le_exp,exp_le_exp]
  exact ⟨F.monotone (by rw [P_half];exact (P_range _).2),
    F.monotone (by rw [P_zero];exact (P_range _).1)⟩

theorem theta_floor (hb : 0 < b) (x : ℝ) :
    2*exp (-(b/4)) ≤ H 1 b x := by
  have hh := (theta hb (1/2)).summable.sum_le_tsum ({-1,0} : Finset ℤ)
    fun i _ => (exp_pos _).le
  apply le_trans _ (theta_extrema hb x).1
  rw [← (theta hb (1/2)).tsum_eq]
  refine le_trans ?_ hh
  norm_num [g]
  ring_nf;exact le_rfl

theorem theta_ceiling (hb : 5.5 ≤ b) : H 1 b 0 ≤ 1.01 := by
  have hh := fold_series (theta (show 0 < b by linarith) 0) fun k => by simp [g]
  simp only [add_zero,Int.cast_zero] at hh
  have hg := (hasSum_geometric_of_lt_one (r := (1/240:ℝ)) (by norm_num) (by norm_num)).mul_right
    (1/240)
  have h := hasSum_le (fun k => ?_) hh hg
  · rw [g,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero] at h
    linarith
  rw [← pow_succ]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (exp_rate hb) _)
  rw [← exp_nat_mul,g,exp_le_exp]
  push_cast
  have hp : 0 ≤ (k:ℝ) := by positivity
  linarith only [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ ((k:ℝ)+1)^2-((k:ℝ)+1) by nlinarith)]
end
end HeatKernel.FirstFoot.Ensemble
