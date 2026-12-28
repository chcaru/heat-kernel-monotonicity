/-
Identification of the reversed single-lift polynomial.
-/
import ClassicalGroups.ExpCompare

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def argument (a : ℕ) (z : ℂ) := (a:ℂ)^2 / (-2*z)

theorem model_entry {a : ℕ} (ha : 0 < a) (b j : ℕ) (z : ℂ) :
    (gapCoeff a b j:ℂ) * (argument a z ^ j / ↑j.factorial) =
      (a.choose j:ℂ) * b.descFactorial j / (-2*z)^j := by
  rw [gapCoeff,argument,div_pow,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h : ((j.factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hz : z = 0
  · subst z
    cases j
    · simp
    simp
  field_simp

def reverseFactor (n : ℕ) (z : ℂ) := ((n-1).factorial:ℂ) / (-2*z)^(n-1)

theorem reversal (hn : 0 < n) (hz : z ≠ 0) :
    reverseFactor n z * laguerre n z = model n (n-1) (argument n z) := by
  rw [laguerre,model,Nat.sub_add_cancel hn,← sum_range_reflect
    (fun l => (n.choose (l+1):ℂ)*(-2*z)^l / ↑l.factorial),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have hh : j ≤ n-1 := by omega
  rw [model_entry hn,show n-1-j+1 = n-j by omega,Nat.choose_symm h.le,reverseFactor,
    ← Nat.factorial_mul_descFactorial hh]
  push_cast
  have he : (-2*z)^(n-1) = (-2*z)^(n-1-j) * (-2*z)^j := by
    rw [← pow_add,Nat.sub_add_cancel hh]
  rw [he]
  have hf : ((n-1-j).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

def normalized (n : ℕ) (z : ℂ) :=
  reverseFactor n z * ∑' v : Fiber n 1, atom v z

def normalizedR (n : ℕ) (T : ℝ) := (normalized n T).re

theorem normalized_Z (hn : 0 < n) (z : ℂ) :
    normalized n z = ((n-1).factorial:ℂ)/(2*z)^(n-1) * Z n 1 z := by
  have hf := Winding.twist hn 1
  simp only [zpow_one] at hf
  rw [normalized,reverseFactor,Z,← hf,neg_mul,neg_pow]
  push_cast
  have he : ((-1:ℂ)^(n-1))⁻¹ = (-1:ℂ)^(n-1) := by rw [← inv_pow,inv_neg,inv_one]
  simp only [div_eq_mul_inv,mul_inv_rev,he]
  ring

theorem normalized_real (hn : 0 < n) (T : ℝ) :
    normalized n T = ↑(normalizedR n T) := by
  rw [normalizedR]
  have h : normalized n T = ↑(((n-1).factorial:ℝ)/(2*T)^(n-1) * ZR n 1 T) := by
    rw [normalized_Z hn,Z_real];push_cast;rfl
  rw [h,Complex.ofReal_re]
end
end HeatKernel.FirstFoot.ShortTime
