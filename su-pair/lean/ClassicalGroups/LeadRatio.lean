/-
The geometric leading factor stays uniformly away from zero in the complex disk.
-/
import ClassicalGroups.ProfileSeries

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def slow (z : ℝ) := z * sigma z

theorem slow_bounds (w : Scale m T z) : 0 < slow z ∧ slow z ≤ 6 := by
  have hz : 0 < z := by linarith [w.left]
  have hh := w.sigma_bounds
  rw [slow]
  exact ⟨mul_pos hz hh.1,(mul_le_mul w.right hh.2.le hh.1.le (by norm_num)).trans (by norm_num)⟩

theorem plus_pos (w : Scale m T z) (hd : |D| < 1/32) : 0 < 1+rate z*D := by
  obtain ⟨hx,hy⟩ := abs_lt.mp hd
  nlinarith [w.rate_bounds.1,w.rate_bounds.2]

theorem minus_pos (w : Scale m T z) (hd : |D| < 1/32) : 0 < 1-slow z*D := by
  obtain ⟨hx,hy⟩ := abs_lt.mp hd
  nlinarith [(slow_bounds w).1,(slow_bounds w).2]

theorem lead_eq (w : Scale m T z) (hd : |D| < 1/32) :
    leading z D = rho z * (1-slow z*D) / (1+rate z*D) := by
  have := plus_pos w hd
  rw [leading,slow,rate,rho] at *
  field_simp
  ring

theorem lead_pos (w : Scale m T z) (hd : |D| < 1/32) : 0 < leading z D := by
  rw [lead_eq w hd]
  exact div_pos (mul_pos w.rho_pos (minus_pos w hd)) (plus_pos w hd)

def fraction (m : ℕ) (T z : ℝ) (s : ℂ) :=
  residual m T z s * (1+rate z*s) / ((rho z:ℂ) * (1-slow z*s))

theorem fraction_eq (w : Scale m T z) (hd : |D| < 1/32) :
    1+fraction m T z D = ↑(rescaled m T D / leading z D) := by
  have hp := plus_pos w hd
  have hn := minus_pos w hd
  have hr := w.rho_pos
  rw [fraction,residual_real w hd,lead_eq w hd]
  norm_cast
  rw [sub_mul,div_mul_cancel₀ _ hp.ne',div_div_eq_mul_div,sub_div,
    div_self (mul_pos hr hn).ne']
  ring

variable {s : ℂ}

theorem numerator (w : Scale m T z) (hs : ‖s‖ < 1/32) : ‖1+(rate z:ℂ)*s‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.rate_bounds.1]
  nlinarith [w.rate_bounds.2,w.rate_bounds.1]

theorem denominator (w : Scale m T z) (hs : ‖s‖ < 1/32) :
    1/4 ≤ ‖(rho z:ℂ) * (1-slow z*s)‖ := by
  have he := norm_sub_norm_le (1:ℂ) ((slow z:ℂ)*s)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (slow_bounds w).1] at he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.rho_pos]
  have hh : 1/2 ≤ ‖1-(slow z:ℂ)*s‖ := by nlinarith [(slow_bounds w).1,(slow_bounds w).2]
  exact (show (1:ℝ)/4 ≤ 1/2*(1/2) by norm_num).trans
    (mul_le_mul w.rho_bounds.1.le hh (by norm_num) w.rho_pos.le)
end
end HeatKernel.FirstFoot.Layer
