/-
The Fourier coefficients of the centered discrete Gaussian ensemble and the generating function of its integer law.
-/
import ClassicalGroups.Inserted

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open Weyl

def coeff (n p : ℕ) (t : ℝ) (k : ℤ) := (exp (-(π^2/t)*(k:ℝ)^2/n):ℂ) * spectrum n p t k

theorem fourier (hn : 0 < n) (ht : 0 < t) (p : ℕ) (z : ℂ) :
    HasSum (fun k => coeff n p t k * character z k) (E n p t z) := by
  refine (expand_ensemble hn ht p z).congr_fun fun k => ?_
  rw [harmonic,coeff,show -(π^2/(n*t))*(k:ℝ)^2 = -(π^2/t)*(k:ℝ)^2/n by ring]
  ring

theorem integral (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    (∫ s in Set.Ioc (0:ℝ) 1, E n p t s * oscillation (-k) s) = coeff n p t k := by
  have h (s : ℝ) : HasSum (fun j => coeff n p t (-j) * oscillation (-j) s) (E n p t s) :=
    (Equiv.neg ℤ).hasSum_iff.mpr (fourier hn ht p s)
  simpa using recover (a := fun j => coeff n p t (-j)) h (-k)

theorem normalization (b : Fin n) (ht : 0 < t) :
    (∫ s in Set.Ioc (0:ℝ) 1, E n 0 t s) = (density t (1:Turns.SU n):ℂ) := by
  simpa [coeff,Weyl.oscillation,Weyl.freq,spectrum_zero b ht,scalar_zero] using
    integral (Fin.pos b) ht 0 0

theorem differentiating (b : Fin n) (ht : 0 < t) (z : ℂ) :
    HasSum (fun k : ℤ => (exp (-(π^2/t)*(k:ℝ)^2/n):ℂ) *
      (-((deriv (fun r => density r (scalar b k)) t:ℝ):ℂ)) * character z k) (E n 1 t z) := by
  simpa only [coeff,spectrum_one b ht] using fourier (Fin.pos b) ht 1 z

def lawFunction (q : IntegerLaw) (w : ℂ) := ∑' k : ℤ, (q.mass k:ℂ)*w^k

theorem law_exp (h : Tails U) (z : ℂ) :
    lawFunction (h.law 0) (Complex.exp z) = canon h 0 z := by
  unfold lawFunction canon Contour.series
  refine tsum_congr fun k => ?_
  simp [Contour.term,Complex.exp_int_mul]

theorem law_one (q : IntegerLaw) : lawFunction q 1 = 1 := by
  simpa [lawFunction] using (Complex.hasSum_ofReal.mpr q.probability).tsum_eq

theorem char_exp (z : ℂ) (k : ℤ) : character z k = Complex.exp (Sampling.turn * z) ^ k := by
  rw [← Complex.exp_int_mul,character,Weyl.freq,Sampling.turn]
  congr 1
  ring

namespace Row

variable (R : Row n T)

theorem Fourier (b : Fin n) (ht : 0 < t) (e : π^2/t = T) (k : ℤ) :
    coeff n 0 t k = (R.law.mass k:ℂ) *
      (density t (1:Turns.SU n) / R.law.mass 0:ℝ) := by
  have hf := R.coefficient_identity b ht e k
  have hm := R.mass_zero
  have hn := MatrixHeat.density_pos (Fin.pos b) ht 1
  rw [coeff,spectrum_zero b ht,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj]
  unfold coefficient at hf
  field_simp at hf ⊢
  linarith

theorem E_law (b : Fin n) (ht : 0 < t) (e : π^2/t = T) (z : ℂ) :
    E n 0 t z = lawFunction R.law (Complex.exp (Sampling.turn*z)) *
      (density t (1:Turns.SU n) / R.law.mass 0:ℝ) := by
  rw [← (fourier R.hn ht 0 z).tsum_eq,lawFunction,← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [R.Fourier b ht e,char_exp,mul_right_comm]

end Row


def G (n : ℕ) (t : ℝ) (w : ℂ) := E n 0 t (Complex.log w / Sampling.turn)

theorem turn_ne : Sampling.turn ≠ 0 := by
  unfold Sampling.turn
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    Complex.I_ne_zero

namespace Row

variable (R : Row n T)

theorem multiplicative (ht : 0 < t) (e : π^2/t = T) {w : ℂ} (hw : w ≠ 0) :
    G n t w = lawFunction R.law w * G n t 1 := by
  rw [G,G,R.E_law ⟨0,R.hn⟩ ht e,R.E_law ⟨0,R.hn⟩ ht e,mul_div_cancel₀ _ turn_ne,
    mul_div_cancel₀ _ turn_ne,Complex.exp_log hw,Complex.exp_log one_ne_zero,law_one,one_mul]

include R in
theorem unit_ne (ht : 0 < t) (e : π^2/t = T) : G n t 1 ≠ 0 := by
  rw [G,R.E_law ⟨0,R.hn⟩ ht e,mul_div_cancel₀ _ turn_ne,Complex.exp_log one_ne_zero,
    law_one,one_mul]
  exact Complex.ofReal_ne_zero.mpr (div_pos
    (MatrixHeat.density_pos R.hn ht _) R.mass_zero).ne'

theorem log_chart (ht : 0 < t) (e : π^2/t = T) (z : ℂ) :
    G n t (Complex.exp z) = canon R.tails 0 z * G n t 1 := by
  rw [R.multiplicative ht e (Complex.exp_ne_zero _),law,law_exp]

end Row

theorem pullback (hn : 0 < n) (ht : 0 < t) (z : ℂ) :
    G n t (Complex.exp (Sampling.turn * z)) = E n 0 t z := by
  obtain ⟨R⟩ := exists_row hn (show 0 < π^2/t by positivity)
  rw [G,R.E_law ⟨0,hn⟩ ht rfl,R.E_law ⟨0,hn⟩ ht rfl,mul_div_cancel₀ _ turn_ne,
    Complex.exp_log (Complex.exp_ne_zero _)]
end
end HeatKernel.FirstFoot.Winding
