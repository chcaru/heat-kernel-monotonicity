/-
Uniqueness of absolutely convergent Fourier series, with negative
frequencies in the argument v. The test interval has length one.
-/
import FirstFoot.WeylExpansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Complex (I)
open MeasureTheory

def freq (h : ℤ) : ℂ := 2*π*I*h

def oscillation (h : ℤ) (v : ℝ) := Complex.exp (freq h * v)

theorem osc_add (h k : ℤ) (v : ℝ) :
    oscillation h v * oscillation k v = oscillation (h+k) v := by
  rw [oscillation,oscillation,oscillation,← Complex.exp_add]
  congr 1
  unfold freq
  push_cast
  ring

theorem osc_sub (h : ℤ) (y v : ℝ) :
    oscillation h (y-v) = oscillation h y * oscillation (-h) v := by
  simp only [oscillation,freq,Complex.ofReal_sub,Int.cast_neg,← Complex.exp_add]
  congr 1
  ring

theorem osc_zero (h : ℤ) : oscillation h 0 = 1 := by simp [oscillation]

theorem norm_osc (h : ℤ) (v : ℝ) : ‖oscillation h v‖ = 1 := by
  rw [oscillation,Complex.norm_exp]
  simp [freq,Complex.mul_re,Complex.mul_im]

theorem osc_period (h : ℤ) : Complex.exp (freq h) = 1 := by
  rw [freq,mul_comm _ (h:ℂ),Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem osc_integral (h : ℤ) :
    (∫ v in Set.Ioc (0:ℝ) 1, oscillation h v) = if h = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split
  · subst h
    simp [oscillation,freq]
  rename_i hh
  have hz : freq h ≠ 0 := by
    unfold freq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hh)
  unfold oscillation
  rw [integral_exp_mul_complex hz]
  simp [osc_period]

theorem recover {F : ℝ → ℂ} {a : ℤ → ℂ}
    (h : ∀ v, HasSum (fun k => a k * oscillation (-k) v) (F v)) (l : ℤ) :
    (∫ v in Set.Ioc (0:ℝ) 1, F v * oscillation l v) = a l := by
  let f := fun (k : ℤ) (v : ℝ) => a k * oscillation (-k + l) v
  have he : (fun v => F v * oscillation l v) = fun v => ∑' k, f k v := by
    funext v
    rw [← (h v).tsum_eq,← tsum_mul_right]
    exact tsum_congr (fun k => by rw [mul_assoc,osc_add])
  have ha : Summable a := by simpa [osc_zero] using (h 0).summable
  have hc (k : ℤ) : Continuous (f k) := by unfold f oscillation; fun_prop
  have hs : Summable (fun k => ∫ v in Set.Ioc (0:ℝ) 1, ‖f k v‖) := by
    simpa [f,norm_mul,norm_osc] using ha.norm
  have hi := hasSum_integral_of_summable_integral_norm (F := f)
    (fun k => (hc k).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hs
  rw [he,← hi.tsum_eq,tsum_eq_single l]
  · simp only [f,integral_const_mul,osc_integral,neg_add_cancel,if_true,mul_one]
  intro k hk
  have hn : -k + l ≠ 0 := by omega
  simp only [f,integral_const_mul,osc_integral,if_neg hn,mul_zero]

end
end HeatKernel.FirstFoot.Weyl
