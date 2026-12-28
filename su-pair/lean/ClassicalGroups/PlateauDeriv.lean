/-
Cauchy bounds for the two real derivatives of the normalized coefficient.
-/
import ClassicalGroups.NormalEstimate

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


variable {f : ℂ → ℂ} {C : ℝ}

def restrictR (f : ℂ → ℂ) (t : ℝ) := (f t).re

theorem AnalyticBound.real_jets (h : AnalyticBound f T (T/4) C) (ht : 0 < T) :
    HasDerivAt (restrictR f) (deriv (restrictR f) T) T ∧
    HasDerivAt (deriv (restrictR f)) (deriv (deriv (restrictR f)) T) T ∧
    |deriv (restrictR f) T| ≤ 8*C/T ∧
    |deriv (deriv (restrictR f)) T| ≤ 128*C/T^2 := by
  have ha := h.1
  have hd (x : ℝ) (hx : (x:ℂ) ∈ Metric.ball (T:ℂ) (T/4)) :
      HasDerivAt (restrictR f) (restrictR (deriv f) x) x :=
    (ha.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex
  have h1 := hd T (Metric.mem_ball_self (by positivity))
  have h2 : HasDerivAt (deriv (restrictR f)) (restrictR (deriv (deriv f)) T) T := by
    refine ((ha.deriv Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds (T:ℂ) (by positivity))).hasDerivAt.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt (x := T)
      (Metric.ball_mem_nhds (T:ℂ) (by positivity : (0:ℝ) < T/4))] with x hx
    exact (hd x hx).deriv
  refine ⟨h1.differentiableAt.hasDerivAt,h2.differentiableAt.hasDerivAt,?_⟩
  have hr : T/8 < T/4 := by linarith
  have hc := ha.diffContOnCl_ball (Metric.closedBall_subset_ball hr)
  have hm := fun x hx => h.2 x (Metric.sphere_subset_ball hr hx)
  rw [h1.deriv,h2.deriv]
  constructor
  · refine (Complex.abs_re_le_norm _).trans
      ((Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hc hm).trans_eq ?_)
    ring
  refine (Complex.abs_re_le_norm _).trans ?_
  have h' := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) hc hm
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at h'
  refine h'.trans_eq ?_
  norm_num
  ring

theorem jets_estimate (p : Plateau n T) :
    HasDerivAt (normalizedR n) (deriv (normalizedR n) T) T ∧
    HasDerivAt (deriv (normalizedR n)) (deriv (deriv (normalizedR n)) T) T ∧
    |deriv (normalizedR n) T| ≤ 8*roof/T ∧
    |deriv (deriv (normalizedR n)) T| ≤ 128*roof/T^2 :=
  (normalized_bounds p).real_jets p.pos
end
end HeatKernel.FirstFoot.ShortTime
