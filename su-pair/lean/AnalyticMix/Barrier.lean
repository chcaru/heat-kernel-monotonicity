/-
Two bounds on a half disk. An elementary quadratic is nonnegative
on the diameter and at least one on the arc, after taking real parts.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Finset Filter Real
open scoped Topology ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Metric

def upper : Set ℂ := closedBall 0 1 ∩ {w : ℂ | 0 ≤ w.im}

def barrier (w : ℂ) := w^2 - 2 * Complex.I * w

theorem real_barrier (w : ℂ) :
    (barrier w).re = w.re^2 - w.im^2 + 2*w.im := by
  simp [barrier,pow_two,Complex.mul_re,Complex.mul_im]

theorem boundary {w : ℂ} (hw : w ∈ frontier upper) :
    ‖w‖ ≤ 1 ∧ (1 ≤ (barrier w).re ∨ (w.im = 0 ∧ 0 ≤ (barrier w).re)) := by
  have h := frontier_inter_subset _ _ hw
  rw [(isClosed_le continuous_const Complex.continuous_im).closure_eq,
    isClosed_closedBall.closure_eq] at h
  rcases h with ⟨h,h0⟩ | ⟨h,h0⟩
  · have hs : ‖w‖ = 1 := by simpa using frontier_closedBall_subset_sphere h
    have h₀ : 0 ≤ w.im := h0
    have h₁ : w.im ≤ 1 := (Complex.im_le_norm w).trans_eq hs
    refine ⟨hs.le,Or.inl ?_⟩
    rw [real_barrier]
    have hh := Complex.sq_norm_sub_sq_re w
    rw [hs] at hh
    nlinarith
  have he : (0:ℝ) = w.im := frontier_le_subset_eq continuous_const Complex.continuous_im h0
  refine ⟨by simpa using h,Or.inr ⟨he.symm,?_⟩⟩
  rw [real_barrier,← he]
  nlinarith [sq_nonneg w.re]

variable {A B t s : ℝ} {F : ℂ → ℂ}

def boost (A B t : ℝ) (w : ℂ) :=
  Complex.exp (((A:ℂ) - ((A+B:ℝ):ℂ) * barrier w) * ((1/t:ℝ):ℂ))

theorem boost_norm (A B t : ℝ) (w : ℂ) :
    ‖boost A B t w‖ = exp ((A - (A+B)*(barrier w).re)/t) := by
  rw [boost,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,mul_one_div]

theorem boosted (ha : 0 < A) (hb : 0 < B) (ht : 0 < t)
    (h : Differentiable ℂ F)
    (hc : ∀ w, ‖w‖ ≤ 1 → ‖F w‖ ≤ exp (B/t))
    (hr : ∀ w, ‖w‖ ≤ 1 → w.im = 0 → ‖F w‖ ≤ exp (-A/t))
    (w : ℂ) (hw : w ∈ upper) : ‖F w * boost A B t w‖ ≤ 1 := by
  have hd : Differentiable ℂ (boost A B t) := by
    unfold boost barrier
    fun_prop
  have hu : Bornology.IsBounded upper := isBounded_closedBall.subset Set.inter_subset_left
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hu (h.mul hd).diffContOnCl
    (fun z hz => ?_) (subset_closure hw)
  obtain ⟨hl,hq⟩ := boundary hz
  rw [Pi.mul_apply,norm_mul,boost_norm]
  rcases hq with hh|⟨he,hh⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (hc z hl) (exp_pos _).le) ?_
    rw [← exp_add,exp_le_one_iff,← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht.le
  refine le_trans (mul_le_mul_of_nonneg_right (hr z hl he) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_one_iff,← add_div]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht.le

theorem propagated (ha : 0 < A) (hb : 0 < B) (ht : 0 < t)
    (h : Differentiable ℂ F)
    (hc : ∀ w, ‖w‖ ≤ 1 → ‖F w‖ ≤ exp (B/t))
    (hr : ∀ w, ‖w‖ ≤ 1 → w.im = 0 → ‖F w‖ ≤ exp (-A/t))
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (hl : 4*(A+B)*s ≤ A) :
    ‖F ((s:ℂ)*Complex.I)‖ ≤ exp (-(A/2)/t) := by
  let w := (s:ℂ)*Complex.I
  have him : w.im = s := by simp [w]
  have hre : w.re = 0 := by simp [w]
  have hw : w ∈ upper := by
    refine ⟨?_,show 0 ≤ w.im by rw [him]; exact hs.1.le⟩
    simpa only [mem_closedBall,dist_zero_right,w,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hs.1,Complex.norm_I,mul_one] using hs.2
  have hh := boosted ha hb ht h hc hr w hw
  rw [norm_mul,boost_norm,← le_div_iff₀ (exp_pos _),one_div,← exp_neg,← neg_div] at hh
  refine hh.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ ht.le))
  rw [real_barrier,him,hre]
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg s)]

end
end HeatKernel.FirstFoot.AnalyticMix
