/-
Primitive of the interaction and elementary gap identities.
-/
import FirstFoot.FourPair

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def pressure (x : ℝ) : ℝ := bose x*(1+bose x)

namespace Pressure

variable {x y : ℝ}

theorem pos (hx : 0 < x) : 0 < pressure x :=
  mul_pos (bose_pos hx) (add_pos one_pos (bose_pos hx))

theorem difference (hx : 0 < x) (h : x ≤ y) :
    bose x - bose y ≤ pressure x - pressure y := by
  have hy := hx.trans_le h
  unfold pressure
  nlinarith only [pow_le_pow_left₀ (bose_pos hy).le (bose_anti hx hy h) 2]

theorem anti : AntitoneOn pressure (Set.Ioi 0) := by
  intro x hx y hy h
  linarith only [difference hx h,bose_anti hx hy h]

theorem sinh_form (hx : 0 < x) : 4*pressure x*sinh (x/2)^2 = 1 := by
  have hc := (div_eq_iff (by positivity : sinh (x/2) ≠ 0)).mp (coth_bose hx)
  have hh := cosh_sq (x/2)
  rw [hc] at hh
  unfold pressure
  linarith only [hh]

theorem cosh_form (hx : 0 < x) : 2*pressure x*(cosh x-1) = 1 := by
  have hc : cosh x = 2*sinh (x/2)^2 + 1 := by
    have h := cosh_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cosh_sq] at h
    rw [h]
    ring
  rw [hc]
  linarith only [sinh_form hx]

theorem force_eq (hx : 0 < x) : force x = 4*pressure x*(1+2*bose x) := by
  have hs : 0 < sinh (x/2) := by positivity
  rw [force,← coth_bose hx]
  field_simp
  linarith only [sinh_form hx]

theorem bose_exp (hx : 0 < x) : bose x = exp (-x)/(1-exp (-x)) := by
  have hx' : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [bose,exp_neg]
  have he : 1-(exp x)⁻¹ = (exp x-1)/exp x := by field_simp
  rw [he]
  field_simp

theorem exp_form (hx : 0 < x) : pressure x = exp (-x)/(1-exp (-x))^2 := by
  have h : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  rw [pressure,bose_exp hx]
  field_simp
  ring

theorem atTop_zero : Tendsto pressure atTop (𝓝 0) := by
  have hb : Tendsto bose atTop (𝓝 0) := by
    have he := tendsto_exp_neg_atTop_nhds_zero
    have h := he.div (he.const_sub 1) (by norm_num)
    have h' : Tendsto (fun x => exp (-x)/(1-exp (-x))) atTop (𝓝 0) := by
      norm_num at h
      exact h
    exact h'.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => (bose_exp hx).symm)
  unfold pressure
  simpa only [zero_mul] using hb.mul (hb.const_add 1)

theorem dbose (hx : 0 < x) : HasDerivAt bose (-pressure x) x := by
  have hx' := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_exp x).sub_const 1) hx'.ne'
  apply h.congr_deriv
  dsimp [pressure,bose]
  field_simp
  ring

theorem deriv (hx : 0 < x) : HasDerivAt pressure (-force x/4) x := by
  have h := (dbose hx).fun_mul ((dbose hx).const_add 1)
  apply h.congr_deriv
  rw [force_eq hx]
  ring

end Pressure

end
end HeatKernel.FirstFoot
