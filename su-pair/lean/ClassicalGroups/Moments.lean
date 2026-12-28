/-
The trigonometric weights have beta moments. A flux identity proves
the recurrence directly, including both singular endpoints.
-/
import ClassicalGroups.Angles
import ClassicalGroups.Jacobi

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

open MeasureTheory

def mean (f : ℝ → ℝ) := (∫ a : Angle, G.weight a * f (point a) ∂arcMeasure) / π

theorem mean_smul (c : ℝ) (f : ℝ → ℝ) :
    G.mean (fun x => c * f x) = c * G.mean f := by
  unfold mean
  simp only [mul_left_comm (G.weight _) c,integral_const_mul,mul_div_assoc]

theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    G.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, G.mean (f i) := by
  simp only [mean,mul_sum,← Finset.sum_div]
  rw [integral_finsetSum]
  intro i hi
  have hc := hf i hi
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

def moment (k : ℕ) := G.mean fun x => x ^ k

theorem moment_zero : G.moment 0 = 1 := by
  simp [moment,mean,weight_total,pi_pos.ne']

theorem flux_power (k : ℕ) (u : ℝ) :
    HasDerivAt (fun θ => G.flux θ * point θ ^ k)
      (G.weight u * ((k+G.alpha) * point u^k -
      (k+G.shift+1) * point u^(k+1))) u := by
  convert (G.flux_deriv u).mul ((point_deriv u).pow k) using 1 <;> try rfl
  simp only [flux,Pi.pow_apply]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    linear_combination - G.weight u * (k+1) * point u^k * point_square u

theorem moment_step (k : ℕ) :
    (k+G.shift+1) * G.moment (k+1) = (k+G.alpha) * G.moment k := by
  let f := fun (n : ℕ) (u : ℝ) => G.weight u * point u ^ n
  have hf (n) : Continuous (f n) := by unfold f; fun_prop
  let a := (k:ℝ)+G.alpha
  let b := (k:ℝ)+G.shift+1
  have h : (∫ u in (0:ℝ)..π, a * f k u - b * f (k+1) u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => G.flux u * point u ^ k)]
    · exact show G.flux π * point π ^ k - G.flux 0 * point 0 ^ k = 0 by simp [flux]
    · intro u _
      convert G.flux_power k u using 1 <;> try rfl
      unfold f a b
      ring
    · exact (show Continuous (fun u => a * f k u - b * f (k+1) u) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((show Continuous (fun u => a * f k u) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun u => b * f (k+1) u) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← arcIntegral,← arcIntegral] at h
  simp only [moment,mean,← mul_div_assoc]
  exact congrArg (fun x => x / π) (sub_eq_zero.mp h).symm

def q (k : ℕ) (x : ℝ) := G.scale k * x^k

theorem scale_step (k : ℕ) :
    G.scale (k+1) = G.scale k * ((k+G.shift+1) / (k+G.alpha)) := by
  rw [scale,scale,prod_range_succ]

theorem normalized (k : ℕ) : G.scale k * G.moment k = 1 := by
  induction k with
  | zero => simp [scale,moment_zero]
  | succ k ih =>
    rw [scale_step,mul_assoc,div_mul_eq_mul_div,moment_step,mul_div_cancel_left₀]
    · exact ih
    · have := G.alpha_pos
      positivity

theorem moment_eq (k : ℕ) : G.moment k = (G.scale k)⁻¹ := by
  apply mul_left_cancel₀ (G.scale_pos k).ne'
  rw [G.normalized,mul_inv_cancel₀ (G.scale_pos k).ne']
end Family
end
end HeatKernel.ClassicalGroups
