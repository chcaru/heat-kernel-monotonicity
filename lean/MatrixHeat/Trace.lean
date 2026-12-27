/-
Real Hilbert-Schmidt estimates in the same speed convention as
the length comparison. Testing a translated increment subtracts
the value of a linear functional at the identity.
-/
import MatrixHeat.Strict

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric Matrix

variable {n : ℕ} {u : Vec n} {t : ℝ}

def proj (A M : Mat n) := (A * M).trace.re

theorem adjTrace (X : Mat n) : (star X).trace.re = X.trace.re := by
  rw [star_eq_conjTranspose,trace_conjTranspose,Complex.star_def,Complex.conj_re]

theorem speed_star (X : Mat n) : speedSq (star X) = speedSq X := by
  rw [speed_trace,speed_trace,star_star,Matrix.trace_mul_comm]

theorem speed_scale (a : ℝ) (X : Mat n) : speedSq (a • X) = a^2 * speedSq X := by
  rw [speed_trace,speed_trace,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    trace_smul,trace_smul,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  ring

theorem trace_square (a : ℝ) (X Y : Mat n) :
    speedSq (a • star X - Y) = a^2 * speedSq X + speedSq Y - 2*a*proj X Y := by
  have he : (star Y * star X).trace.re = (X * Y).trace.re := by
    rw [← star_mul,adjTrace]
  rw [speed_trace,speed_trace,speed_trace,star_sub,star_smul,star_trivial,star_star,
    sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm]
  simp only [trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,he,
    trace_mul_comm X (star X),proj]
  ring

theorem cauchy (X Y : Mat n) : (proj X Y)^2 ≤ speedSq X * speedSq Y := by
  have h (a : ℝ) : 0 ≤ a^2 * speedSq X + speedSq Y - 2*a*proj X Y :=
    (speedSq_nonneg _).trans_eq (trace_square a X Y)
  rcases (speedSq_nonneg X).eq_or_lt with hz|hp
  · have he : proj X Y = 0 := by
      by_contra hn
      have hh := h ((speedSq Y + 1) / proj X Y)
      rw [← hz,mul_zero,zero_add,mul_assoc,div_mul_cancel₀ _ hn] at hh
      linarith [speedSq_nonneg Y]
    rw [he,← hz,zero_pow (by norm_num : 2 ≠ 0),zero_mul]
  have hh := h (proj X Y / speedSq X)
  field_simp at hh
  nlinarith

theorem speed_gap (g : SU n) : speedSq (star g.val - 1) = 2 * gap g := by
  have hu : g.val ∈ unitary (Mat n) := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  rw [speed_trace,star_sub,star_one,star_star,sub_mul,mul_sub,hu.2,mul_one,one_mul]
  simp only [trace_sub,Complex.sub_re,adjTrace,Matrix.trace_one,Complex.natCast_re,Fintype.card_fin,gap]
  ring

end
end HeatKernel.FirstFoot.MatrixHeat
