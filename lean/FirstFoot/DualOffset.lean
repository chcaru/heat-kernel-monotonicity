/-
A quarter-period offset avoids cancellation and a half-period step reverses the limit.
-/
import FirstFoot.DualModes

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ} [NeZero n]

theorem phase_step (n : ℕ) [NeZero n] (v : ℝ) :
    turnPhase n (v+1/n) = -turnPhase n v := by
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold turnPhase
  push_cast
  rw [mul_add,Complex.exp_add,show (n:ℂ)*π*I*(1/n) = π*I by field_simp,
    Complex.exp_pi_mul_I,mul_neg_one]

theorem lead_step (a : Sites n) (v : ℝ) :
    (lead a (v+1/n)).det = -(lead a v).det := by
  rw [two_modes,two_modes,phase_step,inv_neg]
  ring

theorem quarter (n : ℕ) [NeZero n] :
    turnPhase n (1/(2*n)) ^ 2 = -1 := by
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [turnPhase,sq,← Complex.exp_add,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp
  ring

theorem nonzero_offset (a : Sites n) (ha : (principal a).det ≠ 0) :
    ∃ v, (lead a v).det ≠ 0 := by
  by_contra! he
  have h0 := he 0
  rw [two_modes,show turnPhase n 0 = 1 by simp [turnPhase],inv_one,one_mul,one_mul] at h0
  let w : ℝ := 1/(2*n)
  have h := he w
  have hn : turnPhase n w ≠ 0 := Complex.exp_ne_zero _
  rw [two_modes] at h
  have hv := congrArg (fun z => turnPhase n w * z) h
  simp only [mul_add,← mul_assoc,← sq,mul_inv_cancel₀ hn,one_mul,
    mul_zero,show turnPhase n w ^ 2 = -1 from quarter n] at hv
  apply ha
  linear_combination (h0 - hv)/2

theorem lead_steps (a : Sites n) (v : ℝ) (j : ℕ) :
    (lead a (v+j/n)).det = (-1:ℂ)^j * (lead a v).det := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,add_div,← add_assoc,lead_step,ih,pow_succ]
    ring

end DualHeat

end
end HeatKernel.FirstFoot
