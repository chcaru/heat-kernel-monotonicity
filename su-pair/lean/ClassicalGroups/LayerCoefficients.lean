/-
Derivatives at zero of the smooth elementary factors of the edge profile.
-/
import ClassicalGroups.FootSlope

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def curvature (z : ℝ) := z-π^2/3
def amplitude (z : ℝ) := z+z^2*gap z

theorem curv_bounds (w : Scale m T z) : 1/2 ≤ curvature z ∧ curvature z ≤ 12 := by
  rw [curvature]
  constructor <;> nlinarith [w.left,w.right,pi_pos,pi_lt_d2]

theorem amp_bounds (w : Scale m T z) : 0 ≤ amplitude z ∧ amplitude z ≤ 156 := by
  rw [amplitude]
  have hz : 0 < z := by linarith [w.left]
  have hg := w.gap_pos
  refine ⟨by positivity,?_⟩
  nlinarith [w.right,mul_le_of_le_one_right (sq_nonneg z) w.gap_lt.le]

theorem sine_third : iteratedDeriv 3 sine 0 = 0 := by
  have he (x : ℝ) : sine (-x) = sine x := by simp [sine,cardinal]
  have h := iteratedDeriv_comp_neg 3 sine 0
  simp only [he,neg_zero,smul_eq_mul] at h
  linarith

theorem log_second {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h : f 0 = 1) :
    iteratedDeriv 2 (fun x => log (f x)) 0 =
      iteratedDeriv 2 f 0 - (deriv f 0)^2 := by
  have hn : f 0 ≠ 0 := by rw [h];norm_num
  have he : deriv (fun x => log (f x)) =ᶠ[𝓝 0] deriv f / f := by
    filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually_ne hn] with x hx hnx
    exact deriv.log hx.differentiableAt hnx
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_succ (f := f),
    iteratedDeriv_one,iteratedDeriv_one,he.deriv_eq,deriv_div hf.deriv.differentiableAt
      hf.differentiableAt hn,h]
  ring

theorem sine_second : iteratedDeriv 2 sine 0 = π^2/3 := by
  have h := (even_jet cardinal_analytic cardinal_zero (fun _ => by simp [cardinal])).first
  rw [J,iteratedDeriv_one] at h
  unfold sine
  rw [iteratedDeriv_fun_neg,log_second cardinal_analytic cardinal_zero,h,
    show iteratedDeriv 2 cardinal 0 = -π^2/3 from EarlyPeak.s2_exact]
  ring

theorem linear_log (c : ℝ) :
    iteratedDeriv 2 (fun x => log (1+c*x)) 0 = -c^2 := by
  rw [log_second (f := fun x => 1+c*x) (by fun_prop) (by simp),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),iteratedDeriv_const_mul _ (by fun_prop)]
  simp [iteratedDeriv_const,show (fun x : ℝ => x) = id from rfl,iteratedDeriv_id]


theorem adjust_second (z : ℝ) : iteratedDeriv 2 (adjust z) 0 = amplitude z := by
  have h (c : ℝ) : ∀ᶠ x : ℝ in 𝓝 0, 1+c*x ≠ 0 :=
    (show ContinuousAt (fun x : ℝ => 1+c*x) 0 by fun_prop).eventually_ne (by simp)
  have ha (c : ℝ) : ContDiffAt ℝ (↑(2:ℕ)) (fun x => log (1+c*x)) 0 := by
    apply ContDiffAt.log (by fun_prop)
    simp
  have he : adjust z =ᶠ[𝓝 0] fun x =>
      z*(x+x^2/2)+(log (1+(-slow z)*x)-log (1+rate z*x)) := by
    filter_upwards [h (-slow z),h (rate z)] with x hx hy
    rw [adjust,sub_eq_add_neg,← neg_mul,log_div hx hy]
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_fun_add (by fun_prop) ((ha _).sub (ha _)),
    iteratedDeriv_const_mul _ (by fun_prop),iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_div_const,iteratedDeriv_pow,iteratedDeriv_fun_sub (ha _) (ha _),
    linear_log,linear_log]
  norm_num [Nat.descFactorial,show (fun x : ℝ => x) = id from rfl,iteratedDeriv_id,
    amplitude,slow,rate,rho,sigma]
  ring
end
end HeatKernel.FirstFoot.Layer
