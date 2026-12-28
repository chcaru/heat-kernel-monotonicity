/-
The normalized jet coefficients differ from finite exponential polynomials by a controlled analytic remainder.
-/
import ClassicalGroups.RemainderTerm

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open Lattice (Fiber)
theorem jets_on_disk {f : ℂ → ℂ} {C : ℝ} (h : AnalyticBound f T (1/32) C) :
    HasDerivAt (restrictR f) (deriv (restrictR f) T) T ∧
    HasDerivAt (deriv (restrictR f)) (deriv (deriv (restrictR f)) T) T ∧
    |deriv (restrictR f) T| ≤ 64*C ∧
    |deriv (deriv (restrictR f)) T| ≤ 8192*C := by
  have ha := h.1
  have hd (x : ℝ) (hx : (x:ℂ) ∈ Metric.ball (T:ℂ) (1/32)) :
      HasDerivAt (restrictR f) (restrictR (deriv f) x) x :=
    (ha.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex
  have h1 := hd T (Metric.mem_ball_self (by positivity))
  have h2 : HasDerivAt (deriv (restrictR f)) (restrictR (deriv (deriv f)) T) T := by
    refine ((ha.deriv Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds (T:ℂ) (by positivity))).hasDerivAt.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt (x := T)
      (Metric.ball_mem_nhds (T:ℂ) (by positivity : (0:ℝ) < 1/32))] with x hx
    exact (hd x hx).deriv
  refine ⟨h1.differentiableAt.hasDerivAt,h2.differentiableAt.hasDerivAt,?_⟩
  have hr : (1:ℝ)/64 < 1/32 := by norm_num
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



def signed (m h : ℕ) (v : Fiber (m+1) 1) (z : ℂ) := (-1:ℂ)^m * extended m h v z
def tail (m h k : ℕ) (z : ℂ) :=
  (∑' v, signed m h v z) - ∑ v ∈ shells m 1 k, signed m h v z
def remSize (n : ℕ) (T : ℝ) := 1/100000000000 * exp (n-T)

theorem tail_bound {p : Plan} {h : ℕ} {cs : Rows} (hp : p.represents h cs)
    (hu : reserves p.m p.R = true) (ht : (p.dimension:ℝ) ≤ T) :
    AnalyticBound (tail p.m h cs.length) T (1/32) (remSize p.dimension T) := by
  rw [remSize,sub_eq_neg_add,exp_add,← mul_assoc]
  refine EarlyPeak.summing (signed p.m h) (shells p.m 1 cs.length) Subtype.val
    Subtype.val_injective (by positivity)
    (fun v => (extended_diff _ _ v).const_mul _) fun v hv z hz => ?_
  simp only [signed,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact rem_term v hu ht (Plan.budget_ok hp.2.1).2.2.1 (Plan.omitted hp v hv) hz
end
end HeatKernel.FirstFoot.CentralCheck
