/-
Lower bound for the work, with an exact polynomial remainder.
-/
import FirstFoot.BoseShift

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

variable {g d : ℝ}

theorem algebra {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u)
    (hd : u+u^2/2 ≤ d) (hh : (1+p*u)^2 ≤ 2) :
    u^2*(1+p)*(1+3*p) ≤ 2*((1+2*p)*d-1+(1-u)/(1+p*u)^2) := by
  have h : 0 < (1+p*u)^2 := by positivity
  have hi := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (1+p*u)^2*(1+2*p) by positivity)
  have h₁ := mul_nonneg (show 0 ≤ u^2*(2*p+3*p^2) by positivity) (sub_nonneg.mpr hh)
  have h₂ : 0 ≤ u^3*(1+2*p)*p^2 := by positivity
  apply le_of_mul_le_mul_left _ h
  have he := mul_div_cancel₀ (1-u) h.ne'
  linarith only [hi,h₁,h₂,he]

theorem work_bound (hg : 0 < g) (hd : 0 ≤ d)
    (he : pressure g-pressure (g+d) ≤ 1/8) :
    4*pressure g*(loss d)^2*(1+bose g)*(1+3*bose g) ≤ 2*work g d := by
  rw [work_eval hg hd]
  have ha := algebra (bose_pos hg) (loss_nonneg hd)
    (loss_quadratic hd) (shift_bound hg hd he)
  linarith only [mul_le_mul_of_nonneg_left ha (pos hg).le]

theorem converter (hg : 0 < g) :
    pressure g*(1+bose g)*(1+3*bose g) =
      exp (-g)*(1+2*exp (-g))/(1-exp (-g))^4 := by
  have hu := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hg))
  rw [exp_form hg,bose_exp hg]
  field_simp
  ring

theorem work_exp (hg : 0 < g) (hd : 0 ≤ d)
    (he : pressure g-pressure (g+d) ≤ 1/8) :
    4*(loss d)^2*(exp (-g)*(1+2*exp (-g))/(1-exp (-g))^4) ≤ 2*work g d := by
  rw [← converter hg]
  linarith only [work_bound hg hd he]

end Pressure

end
end HeatKernel.FirstFoot
