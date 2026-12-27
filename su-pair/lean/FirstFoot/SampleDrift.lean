/-
A constant additive drift follows when the adjacent sizes add to twice the central size.
-/
import FirstFoot.SampleAffine

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {P F W : ℂ → ℂ} {n : ℕ} {T : ℝ} {a b s : ℂ}

theorem turn_add (n : ℕ) : Complex.exp ((n:ℂ)*turn) = 1 := by
  simpa only [Int.cast_natCast,turn] using Complex.exp_int_mul_two_pi_mul_I (n:ℤ)

theorem turn_ne : turn ≠ 0 := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero

theorem drift (hp : Differentiable ℂ P) (hf : Differentiable ℂ F)
    (h0 : ∀ x : ℝ, P x ≠ 0) (h : Bracket P F W s) (hs : s ≠ 0)
    (hr : Rolls P) (hq : Rolls F)
    (hu : Multiplier P n T a) (hv : Multiplier W (2*n) T b) (ha : a ≠ 0) :
    b = a^2 ∧ ∃ d : ℂ, ∀ z : ℂ, F (z+((2*T:ℝ):ℂ)) =
      a * Complex.exp (n*z) * (F z + d*P z) := by
  obtain ⟨d,he⟩ := affine_shift hp hf h0 h hu hv ha
  have hx : P 0 ≠ 0 := by simpa using h0 0
  have ht := he turn
  rw [add_comm turn,hq.step,turn_add,show F turn = F 0 by simpa using hq.step 0,
    show P turn = P 0 by simpa using hr.step 0] at ht
  have hz := he 0
  rw [mul_zero,Complex.exp_zero,zero_add,mul_zero,zero_add] at hz
  have hc := mul_left_cancel₀ (mul_ne_zero ha one_ne_zero) (ht.symm.trans hz)
  have hv' := mul_right_cancel₀ hx (add_left_cancel hc)
  have hn : s-(b/a^2)*s = 0 :=
    (mul_eq_zero.mp (add_right_cancel (hv'.trans (zero_add d).symm))).resolve_right turn_ne
  have heq : b/a^2 = 1 := mul_right_cancel₀ hs (by rw [one_mul,(sub_eq_zero.mp hn).symm])
  refine ⟨(div_eq_one_iff_eq (pow_ne_zero 2 ha)).mp heq,d,fun z => ?_⟩
  rw [he,hn,heq,one_mul,zero_mul,zero_add]

end Sampling

end
end HeatKernel.FirstFoot
