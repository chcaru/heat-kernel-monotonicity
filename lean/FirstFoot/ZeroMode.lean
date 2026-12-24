/-
A holomorphic periodic function with a constant real shift multiplier has only one possible Fourier mode.
-/
import FirstFoot.EndData

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

open MeasureTheory
open scoped Interval

variable {F : ℂ → ℂ} {p : ℝ} {b : ℂ}

def Scales (F : ℂ → ℂ) (p : ℝ) (b : ℂ) := ∀ z, F (z+p) = b*F z

theorem Scales.mode (h : Scales F p b) (j : ℤ) :
    Scales (Sampling.mode F j) p (Complex.exp (-(j:ℂ)*p)*b) := by
  intro z
  rw [Sampling.mode,Sampling.mode,h z,mul_add,Complex.exp_add]
  ring

theorem supported (h : Scales F p b) (hd : Differentiable ℂ F) (hr : Rolls F) {j : ℤ}
    (hj : Sampling.coeff F j ≠ 0) : b = Complex.exp ((j:ℂ)*p) := by
  have hs := h.mode j
  have hc : Sampling.coeff F j = (Complex.exp (-(j:ℂ)*p)*b)*Sampling.coeff F j := by
    unfold Sampling.coeff
    rw [mul_smul_comm,← intervalIntegral.integral_const_mul]
    rw [vertical_eq (mode_diff hd j) (mode_rolls hr j) 0 p]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show pt p t = pt 0 t+p by simp [pt,add_comm],hs _]
  have he := mul_right_cancel₀ hj (hc.symm.trans (one_mul _).symm)
  rw [neg_mul,Complex.exp_neg] at he
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).mp he |>.symm

theorem constant (hp : 0 < p) (h : Scales F p 1)
    (hd : Differentiable ℂ F) (hr : Rolls F) (z : ℂ) : F z = F 0 := by
  have hz (j : ℤ) (hj : j ≠ 0) : Sampling.coeff F j = 0 := by
    by_contra hn
    have he := supported h hd hr hn
    rw [← Complex.ofReal_intCast,← Complex.ofReal_mul,← Complex.ofReal_exp,
      ← Complex.ofReal_one,Complex.ofReal_inj] at he
    have hw := (exp_eq_one_iff _).mp he.symm
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hj) hp.ne') hw
  have hh (w : ℂ) := two_modes hd hr (fun j hj _ => hz j hj) w
  rw [hh z,hh 0,hz (-1) (by norm_num),zero_mul,zero_mul]

theorem monomial (hp : 0 < p) (h : Scales F p b)
    (hd : Differentiable ℂ F) (hr : Rolls F) (hn : ∃ z, F z ≠ 0) :
    ∃ j : ℤ, ∀ z, F z = F 0 * Complex.exp (j*z) := by
  obtain ⟨j,hj⟩ : ∃ j, Sampling.coeff F j ≠ 0 := by
    by_contra! hh
    obtain ⟨z,hz⟩ := hn
    exact hz (by rw [two_modes hd hr (fun k _ _ => hh k) z,hh,hh,zero_mul,zero_add])
  have hs := h.mode j
  rw [supported h hd hr hj,neg_mul,Complex.exp_neg,inv_mul_cancel₀ (Complex.exp_ne_zero _)] at hs
  refine ⟨j,fun z => ?_⟩
  have he := constant hp hs (mode_diff hd j) (mode_rolls hr j) z
  rw [Sampling.mode,Sampling.mode,mul_zero,Complex.exp_zero,one_mul,neg_mul,Complex.exp_neg] at he
  rw [← he]
  field_simp

end ThetaRows

end
end HeatKernel.FirstFoot
