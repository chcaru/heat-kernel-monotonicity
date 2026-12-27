/-
A repeated-prefix identity gives the exact sine dependence of the leading dual mass.
-/
import FirstFoot.SlopeLimit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m n : ℕ} {x : ℕ → ℂ} {y : ℝ}

theorem chord (hy : 0 < y) (hu : y < 1) : ‖1-rotor y‖ = 2*sin (π*y) := by
  have hh := congrArg (fun z : ℂ => ‖z‖) (halves y).1
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_of_nonneg
    (Mixed.sine hy hu).le,norm_div,Complex.norm_I,mul_one] at hh
  norm_num at hh
  linarith only [hh]

theorem amplitude_form (h : Vanish n (m+1) x 0 m) :
    ∃ c : ℝ, ∀ y : ℝ, ‖momentAt n (m+1) x y 0‖ = c*‖1-rotor y‖^m := by
  induction m generalizing x with
  | zero =>
    refine ⟨‖x 0‖,fun y => ?_⟩
    simp [momentAt,character,Complex.norm_exp,xi]
  | succ m ih =>
    obtain ⟨c,hc⟩ := ih (prefix_origin h)
    refine ⟨c,fun y => ?_⟩
    rw [DualHeat.reduce n (vanishing_sum h) y 0]
    simp only [range_zero,sum_empty,mul_zero,sub_zero,norm_mul,hc,pow_succ]
    ring

theorem leading_sine (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → y < 1 →
    ‖(leading (sites m y 1)).det‖ = c*sin (π*y)^m := by
  obtain ⟨c,hc⟩ := amplitude_form (cofactor_vanish m)
  have he (y : ℝ) (hy : 0 < y) (hu : y < 1) :
      ‖(leading (sites m y 1)).det‖ = c*2^m*sin (π*y)^m := by
    change ‖(leading (extra m y 0)).det‖ = _
    rw [determinant_moment,hc,chord hy hu,mul_pow,mul_assoc]
  refine ⟨_,?_,he⟩
  have hp := norm_pos_iff.mpr (leading_nonzero m 1 (rotor_ne (y := 1/2)
    (by norm_num) (by norm_num)))
  rw [he _ (by norm_num) (by norm_num)] at hp
  exact pos_of_mul_pos_left hp (pow_pos (Mixed.sine (by norm_num) (by norm_num)) _).le

end SlopeLimit

end
end HeatKernel.FirstFoot
