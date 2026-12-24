/-
Unwrapped phase of a single linear factor 1 + exp(x+iθ).
Its logarithmic derivative in the radius is a translated line kernel.
-/
import FirstFoot.PhaseIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory Set
open scoped Interval

open Circle

def atom (θ x : ℝ) := π/2 - arctan ((exp (-x)+cos θ)/sin θ)

namespace Atom

variable {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
include hθ

theorem deriv (x : ℝ) : HasDerivAt (atom θ) (sin θ/2*k (cos θ) x) x := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hc := (valid_cos (Set.Ioo_subset_Ico_self hθ)).denom x
  have hu : 2*exp (-x)*(cosh x+cos θ) = sin θ ^ 2 + (exp (-x)+cos θ)^2 := by
    rw [cosh_eq]
    linarith only [sin_sq_add_cos_sq θ, show exp (-x)*exp x=1 by rw [← exp_add,neg_add_cancel,exp_zero] ]
  have hd := (((((hasDerivAt_id' x).neg.exp).add_const (cos θ)).div_const
    (sin θ)).arctan).const_sub (π/2)
  convert hd using 1 <;> try rfl
  unfold k
  simp only [Pi.neg_apply]
  field_simp
  linarith only [hu]

theorem strict : StrictMono (atom θ) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(deriv hθ x).deriv]
  exact mul_pos (half_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
    ((valid_cos (Set.Ioo_subset_Ico_self hθ)).pos _)

theorem left : Tendsto (atom θ) atBot (𝓝 0) := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hx := tendsto_atTop_add_const_right _ (cos θ)
    (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (hx.atTop_div_const hs)
  unfold atom
  simpa only [Function.comp_def,sub_self] using h.const_sub (π/2)

theorem right : Tendsto (atom θ) atTop (𝓝 θ) := by
  have hc := ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add_const (cos θ)).div_const (sin θ)
  have hv : arctan (cos θ/sin θ) = π/2-θ := by
    apply arctan_eq_of_tan_eq
    · rw [tan_pi_div_two_sub,tan_eq_sin_div_cos,inv_div]
    · exact ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  unfold atom
  simpa only [Function.comp_def,zero_add,hv,sub_sub_cancel] using
    (continuous_arctan.continuousAt.tendsto.comp hc).const_sub (π/2)

theorem refl (x : ℝ) : atom θ x + atom θ (-x) = θ := by
  let f := fun y => atom θ y + atom θ (-y)
  have hd (y : ℝ) : HasDerivAt f 0 y := by
    convert (deriv hθ y).add ((deriv hθ (-y)).comp y (hasDerivAt_id' y).neg) using 1 <;> try rfl
    rw [k_neg]
    ring
  have he (y : ℝ) : f y = f x :=
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y x
  have ht : Tendsto f atTop (𝓝 (f x)) :=
    tendsto_const_nhds.congr (fun y => (he y).symm)
  simpa only [add_zero] using tendsto_nhds_unique ht
    ((right hθ).add ((left hθ).comp tendsto_neg_atTop_atBot))

theorem bound (x : ℝ) : atom θ x ≤ 2/(1+cos θ)*exp x := by
  have hc := valid_cos (Set.Ioo_subset_Ico_self hθ)
  have hc' : 0 < 1+cos θ := by linarith [hc.1]
  have hm : Monotone (fun y => 2/(1+cos θ)*exp y - atom θ y) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun y => ((hasDerivAt_exp y).const_mul _).sub (deriv hθ y)) ?_
    intro y
    change 0 ≤ 2/(1+cos θ)*exp y - sin θ/2*k (cos θ) y
    have h := k_exp (-y)
    rw [k_neg,neg_neg] at h
    have h' := (hc.bound y).trans (mul_le_mul_of_nonneg_left h
      (show 0 ≤ 2/(1+cos θ) by positivity))
    linarith only [h',mul_le_mul_of_nonneg_right (sin_le_one θ) (hc.pos y).le]
  have hl := (tendsto_exp_atBot.const_mul (2/(1+cos θ))).sub (left hθ)
  have h := hm.le_of_tendsto hl x
  simpa using h

end Atom

end
end HeatKernel.FirstFoot
