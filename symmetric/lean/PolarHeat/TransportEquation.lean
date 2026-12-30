/-
Differentiate rescaled moments to solve the radial Euler equations.
-/
import PolarHeat.TransportIntegral

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped unitInterval
open MeasureTheory
variable [CompleteSpace F] {f : E → F}

omit [CompleteSpace F] in
lemma moment_scale (n : ℕ) (f : E → F) (x : E) {t : ℝ} (ht : t ≠ 0) :
    t^(n+1) • moment n f (t • x) = ∫ s in (0:ℝ)..t, s^n • f (s • x) := by
  have h := intervalIntegral.integral_comp_mul_right (a := (0:ℝ)) (b := 1)
    (fun r => r^n • f (r • x)) ht
  rw [zero_mul,one_mul] at h
  rw [← smul_inv_smul₀ ht (∫ s in (0:ℝ)..t, s^n • f (s • x)),← h,
    moment,← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [mul_pow,smul_smul,pow_succ]
  rw [show t^n * t * r^n = t * (r^n * t^n) by ring]

lemma moment_derivative (hf : Continuous f) (n : ℕ) (x : E) :
    HasDerivAt (fun t : ℝ => t^(n+1) • moment n f (t • x)) (f x) 1 := by
  have hc : Continuous (fun r : ℝ => r^n • f (r • x)) := by fun_prop
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 1)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [one_pow,one_smul,one_smul] at hh
  exact hh.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht using moment_scale n f x ht.ne')

lemma moment_equation (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    fderiv ℝ (moment n f) x x + ((n:ℝ)+1) • moment n f x = f x := by
  have hd := ((moment_smooth hf n).differentiable (by simp) x).hasFDerivAt
  have hh := hd.comp_hasDerivAt_of_eq 1 (show HasDerivAt (fun t : ℝ => t • x) x 1 by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x) (by simp)
  have he := ((hasDerivAt_pow (n+1) (1:ℝ)).smul hh).unique
    (moment_derivative hf.continuous n x)
  simpa using he
end
end PolarHeat.Geometry
