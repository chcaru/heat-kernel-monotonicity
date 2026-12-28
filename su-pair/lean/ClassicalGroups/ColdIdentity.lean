/-
Exact identification of the normalized spatial remainder in the Gaussian formula.
-/
import ClassicalGroups.ColdDerivative

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def energy (m : ℕ) (D : ℝ) := 1-1/↑(m+1:ℕ)-2/↑(m+1:ℕ)*D+(1-1/↑(m+1:ℕ))*D^2
def basis (p : ℕ) (D : ℝ) := D^p*(1-D)/sin (π*D)^(p+1)
def constant (p : ℕ) (T : ℝ) :=
  prefactor (p+1) T * π^(p+1) * exp (T-T/↑(p+1+1:ℕ)) * 2^p/p.factorial

theorem constant_pos (p : ℕ) (ht : 0 < T) : 0 < constant p T := by
  have := prefactor_pos (p+1) ht
  unfold constant
  positivity

theorem correction_real (p : ℕ) (ht : 0 < T) (D : ℝ) :
    basis p D+remainderR p T D =
      (p.factorial/(2*T)^p*signedBank (p+1) T D)/sin (π*D)^(p+1) := by
  rw [remainderR,correction,small_real p ht,← Complex.ofReal_mul,← Complex.ofReal_sin,
    ← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re,basis,sub_div]
  ring

theorem K_sine (m : ℕ) (ht : 0 < T) (h : sin (π*D) ≠ 0) :
    K m T D = prefactor m T * signedBank m T D * π^m *
      exp (speed m T*D-bend m T*D^2) / sin (π*D)^m := by
  have hD : π*D ≠ 0 := by intro he;exact h (by rw [he,sin_zero])
  have hd : D ≠ 0 := right_ne_zero_of_mul hD
  have hk := K_bank m ht (D:=D) h
  rw [damp,sinc_of_ne_zero hD,div_pow,mul_pow] at hk
  rw [← hk,exp_sub,neg_mul,exp_neg]
  have := pi_pos
  rw [mul_comm π D] at h
  field_simp

theorem factor (p : ℕ) (ht : 0 < T) (h : sin (π*D) ≠ 0) :
    K (p+1) T D =
      constant p T * exp (-T*energy (p+1) D) * T^p * (basis p D+remainderR p T D) := by
  rw [correction_real p ht,K_sine _ ht h,constant]
  have he : speed (p+1) T*D-bend (p+1) T*D^2 =
      (T-T/↑(p+1+1:ℕ))+(-T*energy (p+1) D) := by
    unfold speed bend energy
    ring
  rw [he,exp_add,mul_pow]
  have hf : (p.factorial:ℝ) ≠ 0 := (by positivity)
  field_simp
end
end HeatKernel.FirstFoot.Cold
