/-
Uniform spectral majorants for the free two-variable heat equation in SU(3) coordinates.
-/
import SmallRanks.Evolution
import Mathlib.Analysis.Calculus.SmoothSeries

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open SmallRanks (freq)

theorem freq_nn (u v : ℝ) : 0 ≤ SmallRanks.freq u v := by
  unfold SmallRanks.freq
  positivity

theorem tone_bound (c : ℂ) (u v t x y : ℝ) :
    ‖(tone c u v t x y).re‖ ≤ ‖c‖ * exp (-t * SmallRanks.freq u v) := by
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  unfold tone
  rw [norm_mul,Complex.norm_exp]
  simp

variable {ι : Type} {u v : ι → ℝ} {c : ι → ℂ}

def Fast (c : ι → ℂ) (u v : ι → ℝ) :=
  ∀ t : ℝ, 0 < t → Summable (fun i => ‖c i‖ * exp (-t * SmallRanks.freq (u i) (v i)))

theorem Fast.moment (h : Fast c u v) (ht : 0 < t) :
    Summable (fun i => ‖c i‖ * exp (-t * SmallRanks.freq (u i) (v i)) *
      SmallRanks.freq (u i) (v i)) := by
  have hs : 0 < t/2 := by positivity
  refine ((h _ hs).mul_right (t/2)⁻¹).of_nonneg_of_le
    (fun i => mul_nonneg (by positivity) (freq_nn _ _)) fun i => ?_
  let q := SmallRanks.freq (u i) (v i)
  have he : exp (-t*q) * q ≤ exp (-(t/2)*q) * (t/2)⁻¹ := by
    rw [show -(t/2)*q = -t*q + (t/2)*q by ring,exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← div_eq_mul_inv,le_div_iff₀ hs]
    linarith [add_one_le_exp (t/2*q)]
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem Fast.derivative (h : Fast c u v) (r : ι → ℝ) (hr : ∀ i, r i = u i ∨ r i = v i) :
    Fast (fun i => c i * (Complex.I * r i)) u v := by
  intro t ht
  refine ((h t ht).add ((h.moment ht).mul_right 6)).of_nonneg_of_le
    (fun i => by positivity) fun i => ?_
  have he : |r i| ≤ 1 + SmallRanks.freq (u i) (v i)*6 := by
    unfold SmallRanks.freq
    rcases hr i with e|e <;> rw [e] <;> apply abs_le.mpr <;> constructor <;>
      nlinarith [sq_nonneg (u i+1),sq_nonneg (u i-1),sq_nonneg (v i-1),sq_nonneg (v i+1)]
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_right_comm]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))

theorem Fast.sum (h : Fast c u v) (ht : 0 < t) (x y : ℝ) :
    Summable (fun i => (tone (c i) (u i) (v i) t x y).re) :=
  (h t ht).of_norm_bounded fun _ => tone_bound _ _ _ _ _ _

def modes (c : ι → ℂ) (u v : ι → ℝ) : Scalar :=
  fun t x y => ∑' i, (tone (c i) (u i) (v i) t x y).re
end
end HeatKernel.FirstFoot.Triangle
