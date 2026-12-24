/-
The two boundary derivatives are computed using h_1 and h_{−1}.
At a pole take the regular part of the latter, encoded by signedBose.
-/
import FirstFoot.CircleBoundary
import FirstFoot.Residual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

open MeasureTheory
open scoped Interval

def kernelPair (p a t : ℝ) := k p (t+a)+k p (t-a)
def primitive (p a t : ℝ) := p*(h p (t+a)+h p (t-a))

theorem kernelPair_even (p a t : ℝ) : kernelPair p a (-t) = kernelPair p a t := by
  rw [kernelPair,kernelPair,show -t+a = -(t-a) by ring,show -t-a = -(t+a) by ring,
    k_neg,k_neg,add_comm]

theorem primitive_odd (p a t : ℝ) : primitive p a (-t) = -primitive p a t := by
  rw [primitive,primitive,show -t+a = -(t-a) by ring,show -t-a = -(t+a) by ring,
    h_neg,h_neg]
  ring

theorem kernelPair_nonneg {p : ℝ} (hp : -1 ≤ p) (a t : ℝ) : 0 ≤ kernelPair p a t :=
  add_nonneg (one_div_nonneg.mpr (by linarith only [one_le_cosh (t+a),hp]))
    (one_div_nonneg.mpr (by linarith only [one_le_cosh (t-a),hp]))

variable {p x y a : ℝ}

private theorem h_endpoint (hp : p^2 = 1) (hx : 0 < cosh x+p) :
    HasDerivAt (h p) (p*k p x) x := by
  have hd := (hasDerivAt_sinh x).div ((hasDerivAt_cosh x).add_const p) hx.ne'
  have he : (cosh x*(cosh x+p)-sinh x*sinh x)/(cosh x+p)^2 = p*k p x := by
    rw [← sq,sinh_sq,k]
    field_simp
    linarith only [hp]
  rw [he] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [h,k,div_eq_mul_inv]

theorem eval_pair (hp : p^2 = 1)
    (hs : ∀ t ∈ [[x,y]], 0 < cosh (t+a)+p ∧ 0 < cosh (t-a)+p) :
    IntervalIntegrable (kernelPair p a) volume x y ∧
    (∫ t in x..y, kernelPair p a t) = primitive p a y-primitive p a x := by
  have hc : ContinuousOn (kernelPair p a) [[x,y]] := by
    exact (continuousOn_const.div
      ((continuous_cosh.comp_continuousOn (continuousOn_id.add continuousOn_const)).add continuousOn_const)
      (fun t ht => (hs t ht).1.ne')).add (continuousOn_const.div
      ((continuous_cosh.comp_continuousOn (continuousOn_id.sub continuousOn_const)).add continuousOn_const)
      (fun t ht => (hs t ht).2.ne'))
  refine ⟨hc.intervalIntegrable,intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    hc.intervalIntegrable⟩
  intro t ht
  have h1 := (h_endpoint hp (hs t ht).1).comp t ((hasDerivAt_id' t).add_const a)
  have h2 := (h_endpoint hp (hs t ht).2).comp t ((hasDerivAt_id' t).sub_const a)
  rw [mul_one] at h1 h2
  have h3 := (h1.fun_add h2).const_mul p
  rw [← mul_add,← mul_assoc,← sq,hp,one_mul] at h3
  exact h3

theorem h_bose (hx : 0 < x) : h (-1) x = 1+2*bose x := by
  have h0 := singular_denom hx.ne'
  have h1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [h,k,bose]
  field_simp
  rw [sinh_eq,cosh_eq,exp_neg]
  field_simp
  ring

theorem h_signed (x : ℝ) :
    h (-1) x = 2*signedBose x + (if 0 < x then 1 else if x < 0 then -1 else 0) := by
  rcases lt_trichotomy 0 x with h|h|h
  · rw [h_bose h,signedBose_pos h,if_pos h,add_comm]
  · subst x
    simp [Circle.h]
  · have h0 := neg_pos.mpr h
    have he := h_bose h0
    rw [h_neg] at he
    rw [if_neg h.not_gt, if_pos h,← neg_neg (signedBose x),← signedBose_neg,signedBose_pos h0]
    linarith

theorem wrap_pair (T p a t : ℝ)
    (h1 : HasSum (fun j : ℤ => k p (t+a+j*(2*T))) (K T p (t+a)))
    (h2 : HasSum (fun j : ℤ => k p (t-a+j*(2*T))) (K T p (t-a))) :
    wrapped T (kernelPair p a) t = J T p a t := by
  suffices h : HasSum (fun j : ℤ => kernelPair p a (t+j*(2*T))) (J T p a t) from h.tsum_eq
  refine (h1.add h2).congr_fun fun j => ?_
  rw [kernelPair, show t+j*(2*T)+a = t+a+j*(2*T) by ring,
    show t+j*(2*T)-a = t-a+j*(2*T) by ring]

end
end HeatKernel.FirstFoot.Circle
