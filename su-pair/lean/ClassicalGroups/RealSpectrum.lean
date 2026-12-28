/-
Even real coefficients at zero power and after Casimir insertion.
-/
import ClassicalGroups.CasimirMoments
import ClassicalGroups.QuadraticMove

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open Transitions

def rate (n : ℕ) (t : ℝ) := π^2 / ((n:ℝ)*t)
def speed (k : ℤ) : ℝ := 2*π*k
def amplitude (n p : ℕ) (t : ℝ) (k : ℤ) := (Winding.spectrum n p t k).re
def harmonic (n p : ℕ) (t : ℝ) (k : ℤ) := lattice (rate n t) k * amplitude n p t k
def realE (n p : ℕ) (t s : ℝ) := (E n p t (s:ℂ)).re

theorem rate_pos (hn : 0 < n) (ht : 0 < t) : 0 < rate n t := by unfold rate;positivity

theorem cos_char (s : ℝ) (k : ℤ) : (character s k).re = cos (speed k*s) := by
  rw [character,← Complex.exp_ofReal_mul_I_re]
  unfold Weyl.freq speed
  push_cast
  congr 2;ring

theorem amplitude_sum (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    HasSum (fun m : Label n => tilted p t m.val * cos (speed k * offset m.val))
      (amplitude n p t k) := by
  apply (Complex.reCLM.hasSum (signal_sum hn ht p k).hasSum).congr_fun
  intro m
  simp [signal,cos_char]

theorem amplitude_even (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    amplitude n p t (-k) = amplitude n p t k := by
  apply (amplitude_sum hn ht p (-k)).unique
  exact (amplitude_sum hn ht p k).congr_fun fun m => by simp [speed]

theorem amplitude_bound (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    |amplitude n p t k| ≤ amplitude n p t 0 := by
  have hh : ∀ m : Label n, 0 ≤ tilted p t m.val := by
    intro m
    by_cases he : Transitions.size m.val = 0
    · simp [tilted,Transitions.mass,he]
    exact mul_nonneg (pow_nonneg (casimir_lower hn he) _) (mass_nonneg _ _)
  rw [← (amplitude_sum hn ht p k).tsum_eq]
  refine (norm_tsum_le_tsum_norm ((amplitude_sum hn ht p k).summable.norm)).trans ?_
  refine hasSum_le ?_ (amplitude_sum hn ht p k).summable.norm.hasSum (amplitude_sum hn ht p 0)
  intro m
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hh m),speed,Int.cast_zero,mul_zero,
    zero_mul,cos_zero]
  exact mul_le_mul_of_nonneg_left (abs_cos_le_one _) (hh m)

theorem harmonic_zero (n p : ℕ) (t : ℝ) : harmonic n p t 0 = amplitude n p t 0 := by
  simp [harmonic,lattice]
theorem harmonic_even (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    harmonic n p t (-k) = harmonic n p t k := by
  simp [harmonic,lattice,amplitude_even hn ht]

theorem harmonic_bound (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    |harmonic n p t k| ≤ lattice (rate n t) k * amplitude n p t 0 := by
  rw [harmonic,abs_mul,abs_of_pos (show 0 < lattice (rate n t) k from exp_pos _)]
  exact mul_le_mul_of_nonneg_left (amplitude_bound hn ht p k) (exp_pos _).le


theorem harmonic_fourier (b : Fin n) (ht : 0 < t) {p : ℕ} (hp : p ≤ 1) (s : ℝ) :
    HasSum (fun k => harmonic n p t k * cos (speed k*s)) (realE n p t s) := by
  apply (Complex.reCLM.hasSum (fourier (Fin.pos b) ht p s)).congr_fun
  intro k
  have he : Winding.spectrum n p t k = (amplitude n p t k:ℂ) := by
    interval_cases p <;> simp [amplitude,spectrum_zero b ht,spectrum_one b ht]
  have hh : -(π^2/t)*(k:ℝ)^2/n = -rate n t*(k:ℝ)^2 := by
    unfold rate
    ring
  simp only [coeff,he,hh,← Complex.ofReal_mul,Complex.reCLM_apply,
    Complex.re_ofReal_mul,cos_char,harmonic,lattice]

theorem harmonic_summable (hn : 0 < n) (ht : 0 < t) (p j : ℕ) :
    Summable (fun k => harmonic n p t k * speed k ^ j) := by
  apply ((((scalar_tilts (rate_pos hn ht)).sum j 0).mul_right
    ((2*π)^j*amplitude n p t 0)).norm).of_norm_bounded
  intro k
  have hh : 0 ≤ amplitude n p t 0 := le_trans (abs_nonneg _) (amplitude_bound hn ht p 0)
  simp only [Real.norm_eq_abs,term,zero_mul,exp_zero,mul_one,speed,coord,
    abs_mul,abs_pow,abs_of_nonneg hh,abs_of_pos (show 0 < 2*π by positivity),
    abs_of_pos (show 0 < lattice (rate n t) k from exp_pos _)]
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (harmonic_bound hn ht p k)
    (show 0 ≤ (2*π)^j*|(k:ℝ)|^j by positivity)]
end
end HeatKernel.FirstFoot.Ensemble
