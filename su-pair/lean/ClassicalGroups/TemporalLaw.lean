/-
Exact logarithmic formulas at the pole and the first central class.
-/
import ClassicalGroups.TimeScale

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open Weyl

def profile (b : Fin n) (T : ℝ) := log (density (π^2/T) (Transitions.scalar b 1))

theorem pole (hn : 0 < n) (ht : 0 < T) :
    log (density (π^2/T) (1:Turns.SU n)) = scale0 n +
      dimHalf n * log T + rho n/T + log (ZR n 0 T) := by
  let b : Fin n := ⟨0,hn⟩
  rw [← Winding.scalar_zero b,central b 0 ht,← common,Int.cast_zero,zero_pow (by norm_num : 2 ≠ 0),
    zero_div,sub_zero,mul_zero,exp_zero,mul_one,log_mul (common_pos hn ht).ne'
      (sector_pos hn ht 0).ne',common_log hn ht]

theorem pole_upper (hn : 0 < n) (w : Window n T) :
    log (density (π^2/T) (1:Turns.SU n)) ≤ scale0 n +
      dimHalf n * log T + rho n/T + 1 := by
  have ht := w.pos
  rw [pole hn ht]
  have h := ((tail_zero w).2 _ (Metric.mem_ball_self (by positivity))).trans
    (exp_le_one_iff.mpr (by linarith : -T/4 ≤ 0))
  simp only [Z_real,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at h
  linarith [(le_abs_self _).trans h,log_le_sub_one_of_pos (sector_pos hn ht 0)]

theorem center_log (b : Fin n) (ht : 0 < T) :
    profile b T = scale0 n + dimHalf n * log T + rho n/T - decay n*T +
      log (ZR n 1 T) := by
  have hn := Fin.pos b
  rw [profile,central b 1 ht,← common,Int.cast_one,one_pow,log_mul
    (mul_pos (common_pos hn ht) (exp_pos _)).ne' (sector_pos hn ht 1).ne',
    log_mul (common_pos hn ht).ne' (exp_pos _).ne',log_exp,common_log hn ht,decay]
  ring

def order (n : ℕ) := dimHalf n + (n:ℝ)-1

theorem temporal (b : Fin n) (ht : 0 < T) :
    profile b T = scale0 n + ((n:ℝ)-1)*log 2 - log (↑(n-1).factorial) +
      order n*log T + rho n/T - decay n*T + log (normalizedR n T) := by
  have hn := Fin.pos b
  rw [center_log b ht,normalized_formula hn,log_mul (by positivity)
    (sector_pos hn ht 1).ne',log_div (by positivity) (by positivity),log_pow,
    log_mul (by positivity) ht.ne',Nat.cast_sub hn,Nat.cast_one,order]
  ring

def score (n : ℕ) (T : ℝ) := order n - rho n/T - decay n*T + correction n T

theorem time_jet (b : Fin n) (p : Plateau n T) :
    HasDerivAt (profile b) (score n T / T) T := by
  have ht := p.pos
  have h := ((jets_estimate p).1.log (normalized_pos p.npos ht).ne')
  have he := ((((((hasDerivAt_id' T).log ht.ne').const_mul (order n)).const_add
    (scale0 n + ((n:ℝ)-1)*log 2 - log (↑(n-1).factorial))).add
    ((hasDerivAt_const T (rho n)).div (hasDerivAt_id' T) ht.ne')).sub
    ((hasDerivAt_id' T).const_mul (decay n))).add h
  refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with t ht
    exact temporal b ht
  rw [score,correction]
  have hn := normalized_pos p.npos ht
  field_simp
  ring
end
end HeatKernel.FirstFoot.ShortTime
