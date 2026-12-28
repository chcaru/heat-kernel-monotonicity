/-
Exponential separation of the height of the peak from all sufficiently late times.
-/
import ClassicalGroups.ScoreZero
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open Weyl

theorem center_lower (b : Fin n) (p : Plateau n T) :
    scale0 n + dimHalf n * log T - T - 17 ≤ profile b T := by
  have ht := p.pos
  have hc := (disk_arg p (Metric.mem_closedBall_self
    (by positivity : 0 ≤ T/4))).2.2
  rw [reverseFactor,norm_div,Complex.norm_natCast,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hc
  have he : floorVal ≤ ZR n 1 T := by
    refine (normalized_lower p).trans ?_
    rw [normalized_formula p.npos]
    exact mul_le_of_le_one_left (sector_pos p.npos ht _).le hc
  have hl := log_le_log floor_pos he
  rw [floorVal,log_div (by positivity) (by positivity),log_exp] at hl
  rw [center_log b ht]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_right (decay_bound p.hn).2 ht.le,div_nonneg (rho_nonneg p.npos) ht.le]

theorem Large.comparison (h : Large n) (b : Fin n) :
    log (density (π^2/start n) (1:Turns.SU n)) < profile b ((n:ℝ)^2/2) := by
  have p := h.plateau
  have hs := p.pos
  have hl := h.big
  have hp := p.mono (show start n ≤ (n:ℝ)^2/2 by unfold start;nlinarith)
  refine lt_of_le_of_lt (pole_upper p.npos p.toWindow) (lt_of_lt_of_le ?_ (center_lower b hp))
  have hlog : log ((n:ℝ)^2/2) = log (8:ℝ) + log (start n) := by
    rw [← log_mul (by norm_num) hs.ne']
    unfold start
    congr 1;ring
  have h8 : 2 ≤ log (8:ℝ) := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num;linarith [log_two_gt_d9]
  have hd : 0 ≤ dimHalf n := by unfold dimHalf;nlinarith
  have hr := mul_le_mul_of_nonneg_left h8 hd
  rw [hlog]
  unfold dimHalf at *
  linarith [rho_control p,h.sq]
end
end HeatKernel.FirstFoot.ShortTime
