/-
Derivative recursion and positivity from boundary values.
-/
import ClassicalGroups.RowDerivative

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def waves (d x : ℝ) : Rows → ℝ
  | [] => 0
  | p::ps => atReal x p + exp (d*x)*waves d x ps

def wave (d : ℝ) (ps : Rows) (x : ℝ) := waves d x ps

theorem derivative_wave (d a : ℤ) (ps : Rows) (x : ℝ) :
    HasDerivAt (wave d ps) (waves d x (liftRows d a ps) - a*waves d x ps) x := by
  induction ps generalizing a with
  | nil => simp only [waves,liftRows,mul_zero,sub_zero]
           exact hasDerivAt_const x (0:ℝ)
  | cons p ps ih =>
    rw [liftRows,waves,at_applyD,waves]
    have h := (at_deriv p x).add ((((hasDerivAt_id' x).const_mul (d:ℝ)).exp).mul (ih (a+d)))
    simp only [wave,Int.cast_add] at h
    convert h using 1 <;> first | rfl | ring

theorem wave_origin (d : ℝ) (ps : Rows) : waves d 0 ps = (originSum ps:ℝ) := by
  induction ps with
  | nil => simp [waves,originSum]
  | cons p ps ih => cases p <;> simp [waves,originSum,atReal,ih]

theorem wave_step (p : Coeffs) (ps : Rows) (x : ℝ) :
    HasDerivAt (wave 2 (p::ps)) (waves 2 x (slope p :: liftRows 2 2 ps)) x := by
  have h := derivative_wave 2 0 (p::ps) x
  rw [liftRows,zero_add,waves,at_applyD] at h
  simpa [waves] using h

theorem positiveOn_spec {ps : Rows} (h : positiveOn r ps = true)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ waves 2 x ps := by
  induction r generalizing ps x with
  | zero => cases ps <;> simp [positiveOn,waves] at *
  | succ r ih =>
    cases ps with
    | nil => simp [waves]
    | cons p ps =>
      cases p with
      | nil =>
        rw [positiveOn] at h
        rw [waves,atReal,zero_add]
        exact mul_nonneg (exp_pos _).le (ih h x hx)
      | cons a p =>
        simp only [positiveOn,Bool.and_eq_true,decide_eq_true_eq] at h
        have hd := wave_step (a::p) ps
        have h0 : 0 ≤ wave 2 ((a::p)::ps) 0 := by
          rw [wave,wave_origin];exact_mod_cast h.1
        have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
          (fun x hx => (hd x).deriv.symm ▸ ih h.2 x (interior_subset hx))
        exact h0.trans (hm (Set.self_mem_Ici) hx hx)
end
end HeatKernel.FirstFoot.CentralCheck
