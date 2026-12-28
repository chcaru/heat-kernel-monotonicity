/-
Explicit slack inequalities for the first peak. All dimension cutoffs in this route are auxiliary.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import ClassicalGroups.TemporalLaw

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def start (n : ℕ) := (n:ℝ)^2/16

structure Large (n : ℕ) : Prop where
  plateau : Plateau n (start n)
  big : (4096:ℝ) ≤ n
  errors : errorCap ≤ n

theorem large : ∀ᶠ n : ℕ in atTop, Large n := by
  filter_upwards [plateau_wide,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4096:ℝ)),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop errorCap)] with n h b e
  exact ⟨h,b,e⟩

theorem rho_nonneg (hn : 0 < n) : 0 ≤ rho n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 ≤ (n:ℝ)^2-1 := by nlinarith
  unfold rho;positivity

theorem rho_upper (hn : 0 < n) : rho n ≤ 2*(n:ℝ)^3 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 ≤ (n:ℝ)^2-1 := by nlinarith
  have hp : π^2 ≤ 16 := by nlinarith [pi_pos,pi_lt_four]
  unfold rho
  linarith [mul_le_mul_of_nonneg_right hp
    (show (0:ℝ) ≤ n*((n:ℝ)^2-1) by positivity),show 0 ≤ (n:ℝ)^3 by positivity]

theorem rho_control (p : Plateau n T) : rho n/T ≤ 32*n := by
  rw [div_le_iff₀ p.pos]
  linarith [rho_upper p.npos,mul_le_mul_of_nonneg_left p.order (by positivity : (0:ℝ) ≤ n)]

theorem decay_bound (hn : 2 ≤ n) : 1/2 ≤ decay n ∧ decay n ≤ 1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold decay
  refine ⟨?_,sub_le_self _ (by positivity)⟩
  have hh : 1/(n:ℝ) ≤ 1/2 := by gcongr
  linarith

theorem fixed_negative (hn : 2 ≤ n) : ∀ᶠ T : ℝ in atTop, score n T < 0 := by
  filter_upwards [plateau_fixed hn,eventually_gt_atTop (2*(order n+errorCap))] with T p he
  unfold score
  linarith [mul_le_mul_of_nonneg_right (decay_bound hn).1 p.pos.le,
    div_nonneg (rho_nonneg p.npos) p.pos.le, (le_abs_self _).trans (correction_bound p)]

theorem Large.decay (h : Large n) : 3/4 ≤ decay n := by
  have hn := h.big
  have hh : 1/(n:ℝ) ≤ 1/4 := by gcongr; linarith
  unfold ShortTime.decay;linarith

theorem Large.sq (h : Large n) : 4096*(n:ℝ) ≤ (n:ℝ)^2 := by
  nlinarith [h.big]
end
end HeatKernel.FirstFoot.ShortTime
