/-
Cancellation of the scalar factors, including the square root of n
from the trace constraint and the Casimir shift for Haar probability.
-/
import FirstFoot.WeylExtract
import FirstFoot.MatrixRise

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

def rhoSq (n : ℕ) : ℝ := n*((n:ℝ)^2-1)/12

def factorials (n : ℕ) : ℝ := ∏ i : Fin n, (i.val.factorial:ℝ)

def constant (n : ℕ) (t : ℝ) : ℝ :=
  (4*π)^degree n * factorials n * exp (-t * rhoSq n)

theorem factorials_pos (n : ℕ) : 0 < factorials n :=
  prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos i.val

theorem constant_pos (n : ℕ) (t : ℝ) : 0 < constant n t := by
  unfold constant
  have := factorials_pos n
  positivity

theorem square_factors (hn : 0 < n) (ht : 0 < T) :
    (√(T/π))^n * (√(π/T))^(n-1) = √(T/π) := by
  have he : √(T/π) * √(π/T) = 1 := by
    rw [← Real.sqrt_mul (by positivity),div_mul_div_cancel₀ pi_ne_zero,div_self ht.ne',sqrt_one]
  calc
    _ = (√(T/π))^(n-1+1) * (√(π/T))^(n-1) := by rw [Nat.sub_add_cancel hn]
    _ = _ := by rw [pow_succ,mul_right_comm,← mul_pow,he,one_pow,one_mul]

theorem scale_identity (hn : 0 < n) (ht : 0 < T) :
    n * prefactor n T * Turns.scale n T = constant n (π^2/T) := by
  have he : √(n*T/π) = √n * √(T/π) := by rw [mul_div_assoc,Real.sqrt_mul (by positivity)]
  have he' : -π^2*n*((n:ℝ)^2-1)/(12*T) = -(π^2/T)*rhoSq n := by
    unfold rhoSq
    field_simp
  have hs : (2*T)^degree n * (2*π/T)^degree n = (4*π)^degree n := by
    rw [← mul_pow,show 2*T*(2*π/T) = 4*π by field_simp; ring]
  have ha : (√n)^2 = n := Real.sq_sqrt (by positivity)
  rw [prefactor,he,Turns.scale,he',constant]
  change (n:ℝ) * ((2*T)^degree n * (√(T/π))^n / (√n * √(T/π))) *
    (factorials n / √n * (√(π/T))^(n-1) * (2*π/T)^degree n * exp _) = _
  have hsn : (√n:ℝ) ≠ 0 := by positivity
  have hst : (√(T/π):ℝ) ≠ 0 := by positivity
  rw [← hs]
  field_simp
  linear_combination factorials n * ((n:ℝ) * square_factors hn ht - √(T/π) * ha)

end
end HeatKernel.FirstFoot.Weyl
