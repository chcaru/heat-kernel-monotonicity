/-
Limits with errors smaller than every inverse power of the time parameter.
-/
import FirstFoot.GaussData

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

def Fast (f : ℝ → ℝ) (a : ℝ) :=
  ∀ p : ℕ, Tendsto (fun t => t^p*(f t-a)) atTop (𝓝 0)

namespace Fast

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem limit (h : Fast f a) : Tendsto f atTop (𝓝 a) := by
  simpa using (h 0).add_const a

theorem scale (h : Fast f a) (c : ℝ) : Fast (fun t => c*f t) (c*a) := by
  intro p
  have hh := (h p).const_mul c
  rw [mul_zero] at hh
  exact hh.congr fun _ => by ring

theorem add (h : Fast f a) (k : Fast g b) : Fast (fun t => f t + g t) (a+b) := by
  intro p
  have hh := (h p).add (k p)
  rw [add_zero] at hh
  exact hh.congr fun _ => by ring

theorem sub (h : Fast f a) (k : Fast g b) : Fast (fun t => f t - g t) (a-b) := by
  intro p
  have hh := (h p).sub (k p)
  rw [sub_zero] at hh
  exact hh.congr fun _ => by ring

theorem multiply (h : Fast f 0) : Fast (fun t => t*f t) 0 := by
  intro p
  simpa only [pow_succ,sub_zero,mul_assoc] using h (p+1)

theorem rate {d : ℝ} (hd : 0 < d) (p : ℕ) :
    Tendsto (fun t : ℝ => t^p * exp (-(t-1)*d)) atTop (𝓝 0) := by
  have hh := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
    (tendsto_id.const_mul_atTop hd)).mul_const (exp d / d^p)
  rw [zero_mul] at hh
  refine hh.congr fun t => ?_
  simp only [Function.comp_apply,id_eq,mul_pow,show -(t-1)*d = -(d*t)+d by ring,exp_add]
  field_simp

theorem compare {d C : ℝ} (hd : 0 < d)
    (h : ∀ t, 1 ≤ t → |f t-a| ≤ exp (-(t-1)*d)*C) : Fast f a := by
  intro p
  have hk := (rate hd p).mul_const C
  rw [zero_mul] at hk
  apply squeeze_zero_norm' _ hk
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ t) _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht) (pow_nonneg (by linarith) _)

end Fast

end Terminal

end
end HeatKernel.FirstFoot
