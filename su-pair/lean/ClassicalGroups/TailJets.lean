/-
Cauchy estimates and the decomposition into an elementary polynomial and a differentiable error.
-/
import ClassicalGroups.LaguerreEnvelope

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


theorem jets_on_unit {f : ℂ → ℂ} {C : ℝ} (h : AnalyticBound f T 1 C) :
    HasDerivAt (restrictR f) (deriv (restrictR f) T) T ∧
    HasDerivAt (deriv (restrictR f)) (deriv (deriv (restrictR f)) T) T ∧
    |deriv (restrictR f) T| ≤ 2*C ∧
    |deriv (deriv (restrictR f)) T| ≤ 8*C := by
  have ha := h.1
  have hd (x : ℝ) (hx : (x:ℂ) ∈ Metric.ball (T:ℂ) 1) :
      HasDerivAt (restrictR f) (restrictR (deriv f) x) x :=
    (ha.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex
  have h1 := hd T (Metric.mem_ball_self (by positivity))
  have h2 : HasDerivAt (deriv (restrictR f)) (restrictR (deriv (deriv f)) T) T := by
    refine ((ha.deriv Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds (T:ℂ) (by positivity))).hasDerivAt.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt (x := T)
      (Metric.ball_mem_nhds (T:ℂ) (by positivity : (0:ℝ) < 1))] with x hx
    exact (hd x hx).deriv
  refine ⟨h1.differentiableAt.hasDerivAt,h2.differentiableAt.hasDerivAt,?_⟩
  have hr : (1:ℝ)/2 < 1 := by norm_num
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


def err (n : ℕ) := restrictR (remainder n)

theorem norm_err (w : Range n T) : |err n T| ≤ error n T :=
  (Complex.abs_re_le_norm _).trans ((error_bound w).2 _ (Metric.mem_ball_self zero_lt_one))

theorem lag_model {a b : ℕ} (ha : 0 < a) (T : ℝ) :
    model a b (argument a T) = (P a b T:ℂ) := by
  unfold P p u model
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [model_entry ha]
  push_cast
  simp only [div_eq_mul_inv,one_mul,inv_pow]

theorem split_eq (hn : 0 < n) (ht : 0 < T) :
    normalizedR n T = P n (n-1) T + err n T := by
  have hh : normalized n T = (P n (n-1) T:ℂ) + remainder n T := by
    rw [← lag_model hn,← reversal hn (by exact_mod_cast ht.ne'),remainder,normalized]
    ring
  rw [normalizedR,hh,Complex.add_re,Complex.ofReal_re];rfl

theorem analytic_err (w : Range n T) :
    HasDerivAt (err n) (deriv (err n) T) T ∧
    HasDerivAt (deriv (err n)) (deriv (deriv (err n)) T) T ∧
    |deriv (err n) T| ≤ 2*error n T ∧
    |deriv (deriv (err n)) T| ≤ 8*error n T := jets_on_unit (error_bound w)
end
end HeatKernel.FirstFoot.EarlyPeak
