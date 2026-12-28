/-
Locally uniform majorants for the differentiated series, including the complex half-plane.
-/
import ClassicalGroups.FirstEnergy
import Mathlib.Analysis.Calculus.SmoothSeries

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

def mass (t : ℝ) (m : Fin n → ℤ) :=
  size m ^ 2 * exp (-t * casimir m) / n.factorial

def decay (t : ℝ) (m : Fin n → ℤ) := casimir m * wave 1 t m

def modeC (m : Fin n → ℤ) (z : ℂ) :=
  (cosine 1 m * size m ^ 2 / n.factorial : ℝ) * Complex.exp (-z * (casimir m : ℂ))

theorem mass_sum (b : Fin n) (ht : 0 < t) :
    Summable (fun m : Label n => mass t m.val) := by
  have hh : ∀ m : Fin n → ℤ, cosine 0 m = 1 := by
    intro m
    simp [cosine,root,Turns.phase]
  simpa only [wave,hh,one_mul,mass] using (central_sum b 0 ht).summable

theorem mass_nonneg (t : ℝ) (m : Fin n → ℤ) : 0 ≤ mass t m := by
  unfold mass
  positivity

theorem wave_le (t : ℝ) (m : Fin n → ℤ) : |wave 1 t m| ≤ mass t m := by
  rw [wave,mul_div_assoc,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (cos_abs _ _) |>.trans
    (le_of_eq (abs_of_nonneg (mass_nonneg t m)))

theorem mass_le (hn : 2 ≤ n) {s t : ℝ} (hst : s ≤ t) (m : Fin n → ℤ) :
    mass t m ≤ mass s m := by
  by_cases h : size m = 0
  · simp [mass,h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hst) (energy_nonneg hn h))) (sq_nonneg _)

theorem bound_decay (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hst : s+s ≤ t) (m : Fin n → ℤ) :
    |decay t m| ≤ s⁻¹ * mass s m := by
  by_cases h : size m = 0
  · simp [mass,decay,wave,h]
  have hp := energy_nonneg hn h
  rw [decay,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left ((wave_le t m).trans (mass_le hn hst m)) hp).trans ?_
  rw [← mul_le_mul_iff_right₀ hs,← mul_assoc,mul_inv_cancel_left₀ hs.ne']
  refine (mul_le_mul_of_nonneg_right (show s*casimir m ≤ exp (s*casimir m) by
    linarith [add_one_le_exp (s*casimir m)]) (mass_nonneg _ _)).trans (le_of_eq ?_)
  unfold mass
  rw [← mul_div_assoc,mul_left_comm,← exp_add]
  ring_nf

theorem modeC_real (t : ℝ) (m : Fin n → ℤ) : modeC m t = wave 1 t m := by
  unfold modeC wave
  push_cast
  ring

theorem modeC_deriv (z : ℂ) (m : Fin n → ℤ) :
    HasDerivAt (modeC m) (-(casimir m:ℂ) * modeC m z) z := by
  unfold modeC
  convert (((hasDerivAt_id' z).neg.mul_const (casimir m : ℂ)).cexp.const_mul
    ((cosine 1 m * size m^2 / n.factorial:ℝ):ℂ)) using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

theorem modeC_norm (z : ℂ) (m : Fin n → ℤ) :
    ‖-(casimir m:ℂ) * modeC m z‖ = |decay z.re m| := by
  simp only [modeC,decay,wave,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,abs_div,abs_mul,abs_of_pos (exp_pos _)]
  ring
end
end HeatKernel.FirstFoot.Transitions
