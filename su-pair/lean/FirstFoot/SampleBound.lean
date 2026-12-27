/-
Lower bounds on the Fourier transform, with at most one distinguished factor.
-/
import FirstFoot.SampleEntire
import FirstFoot.SampleBit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {U : ℤ → ℝ} {x t δ : ℝ}

theorem fourier_limit (h : Tails U) (x t : ℝ) :
    Tendsto (fun n => fourier (trunc U x n).mass t) atTop (𝓝 (fourier (h.law x).mass t)) := by
  have hr := (Complex.continuous_ofReal.tendsto _).comp ((h.active x).conv.cosine t)
  have hi := (Complex.continuous_ofReal.tendsto _).comp ((h.active x).conv.sine t)
  have he := hr.add (hi.mul_const Complex.I)
  have hw (p : IntegerLaw) : (p.evenPart t:ℂ) + (p.oddPart t:ℂ)*Complex.I = fourier p.mass t := by
    rw [← (transform _ _).1,← (transform _ _).2,Complex.re_add_im]
  simp only [Function.comp_def,hw] at he
  exact he

theorem log_lower (h : Tails U) {w : ℤ → ℝ} {s : ℝ} (hw : HasSum w s)
    (hr : ∀ j, exp (w ((j:ℕ)+1 : ℤ)) ≤ bitNorm (rightArg U x j) t)
    (hl : ∀ j : ℕ, exp (w (-(j:ℤ))) ≤ bitNorm (leftArg U x j) t) :
    exp s ≤ ‖fourier (h.law x).mass t‖ := by
  refine le_of_tendsto_of_tendsto' (Real.continuous_exp.continuousAt.tendsto.comp
    (paired_series hw).tendsto_sum_nat)
    (fourier_limit h x t).norm fun n => ?_
  simp only [Function.comp_apply]
  induction n with
  | zero =>
    have he : fourier point.mass t = 1 := by
      apply Complex.ext <;> simp [(transform _ _).1,(transform _ _).2,even_point,odd_point]
    simp [trunc,partialLaw,he]
  | succ n ih =>
    simp only [sum_range_succ,exp_add]
    change _ ≤ ‖fourier ((trunc U x n).plus (pair U x n)).mass t‖
    rw [plus_norm,pair_norm]
    exact mul_le_mul ih (mul_le_mul (hr n) (hl n) (exp_pos _).le (norm_nonneg _))
      (by positivity) (norm_nonneg _)

def cloud (U : ℤ → ℝ) (x : ℝ) := ∑' i, fall (x-U i)

theorem cloud_sum (h : Tails U) (x : ℝ) : HasSum (fun i => fall (x-U i)) (cloud U x) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_ (h x)
  intro i
  rw [fall,odds]
  split
  · rw [exp_le_exp]
    linarith only [le_abs_self (x-U i)]
  rw [exp_le_exp]
  linarith only [neg_le_abs (x-U i)]

theorem penalized (h : Tails U) (hd : 0 < δ) {w : ℤ → ℝ} {s : ℝ} (hw : HasSum w s)
    (hb : ∀ i y, |y| = |x-U i| → δ ≤ |y| ∧ w i = 0 ∨ exp (w i) ≤ bitNorm y t) :
    exp s * exp (-(cost δ * cloud U x)) ≤ ‖fourier (h.law x).mass t‖ := by
  have hp (i : ℤ) (y : ℝ) (he : |y| = |x-U i|) :
      exp (w i + -(cost δ * fall (x-U i))) ≤ bitNorm y t := by
    rcases hb i y he with ⟨hy,hw'⟩|hy
    · rw [hw',zero_add,fall,← he]
      exact single_lower hd hy t
    rw [exp_add]
    refine le_trans (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr ?_)) hy
    exact neg_nonpos.mpr (mul_nonneg (cost_pos hd).le (exp_pos _).le)
  rw [← exp_add]
  refine log_lower h (hw.add (((cloud_sum h x).mul_left (cost δ)).neg))
    (fun i => hp _ _ rfl) (fun i => hp _ _ ?_)
  exact abs_sub_comm _ _

theorem far (h : Tails U) (hd : 0 < δ) (hx : ∀ i, δ ≤ |x-U i|) (t : ℝ) :
    exp (-(cost δ * cloud U x)) ≤ ‖fourier (h.law x).mass t‖ := by
  simpa using penalized (x := x) (t := t) h hd (show HasSum (fun _ : ℤ => (0:ℝ)) 0 from hasSum_zero)
    (fun i _ he => Or.inl ⟨he.symm ▸ hx i,rfl⟩)

theorem near (h : Tails U) (hd : 0 < δ) (i : ℤ)
    (hi : ∀ j, j ≠ i → δ ≤ |U i-U j|) (t : ℝ) :
    ‖1+cis t‖/2 * exp (-(cost δ * cloud U (U i))) ≤ ‖fourier (h.law (U i)).mass t‖ := by
  rcases (show 0 ≤ ‖1+cis t‖/2 by positivity).eq_or_lt with hh|hh
  · rw [← hh,zero_mul]
    exact norm_nonneg _
  nth_rw 1 [← exp_log hh]
  refine penalized h hd (hasSum_ite_eq i _) fun j y he => ?_
  by_cases hj : j = i
  · subst j
    simp only [sub_self,abs_zero,abs_eq_zero] at he
    right
    rw [he,if_pos rfl,exp_log hh,single_center]
  left
  exact ⟨he.symm ▸ hi j hj,if_neg hj⟩

end Sampling

end
end HeatKernel.FirstFoot
