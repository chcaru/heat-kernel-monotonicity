/-
The occupation mean identifies the two labels straddling the tilt up to a fixed error in position.
-/
import FirstFoot.EndTail

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

open RayCount

variable {n : ℕ} {x T : ℝ} {X : ℤ → ℝ}

theorem form (i : ℤ) : tiltTerm X x i = prob (X i-x) - if i ≤ 0 then 1 else 0 := by
  rw [tiltTerm,logistic,prob]

theorem upper_sum (hx : Tails X) (hr : OrderedLift n T X) (ht : margin n ≤ 2*T)
    (j : ℤ) (hj : x+margin n ≤ X (j+1)) :
    (hx.law x).mean ≤ j+1/2 := by
  have ha : 0 ≤ 2*T := (by unfold margin; positivity : 0 ≤ margin n).trans ht
  have hs (i : ℤ) : (2*(n:ℝ)+1)*(tiltTerm X x i-cutoff j i) ≤
      tiltTerm X (x+2*T) i-tiltTerm X x i := by
    simp only [form,cutoff,sub_sub_sub_cancel_right]
    rw [show X i-(x+2*T) = X i-x-2*T by ring]
    split
    next hi =>
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (range_le _))).trans
          (sub_nonneg.mpr (prob_anti (sub_le_self _ ha)))
    next hi =>
      rw [sub_zero]
      exact small_tail (by linarith [hr.strict.monotone (show j+1 ≤ i by omega)]) ht
  have he := hasSum_le hs (((mean_sum hx x).sub (cutoff_sum j)).mul_left _)
    ((mean_sum hx _).sub (mean_sum hx x))
  rw [mean_period hx hr] at he
  by_contra! hh
  nlinarith only [he,hh,mul_pos (by positivity : 0 < 2*(n:ℝ)+1) (sub_pos.mpr hh)]

theorem lower_sum (hx : Tails X) (hr : OrderedLift n T X) (ht : margin n ≤ 2*T)
    (j : ℤ) (hj : X j ≤ x-margin n) :
    j-1/2 ≤ (hx.law x).mean := by
  have ha : 0 ≤ 2*T := (by unfold margin; positivity : 0 ≤ margin n).trans ht
  have hs (i : ℤ) : (2*(n:ℝ)+1)*(cutoff j i-tiltTerm X x i) ≤
      tiltTerm X x i-tiltTerm X (x-2*T) i := by
    simp only [form,cutoff,sub_sub_sub_cancel_right]
    split
    next hi =>
      have he := small_tail (u := x-X i) (by linarith [hr.strict.monotone hi]) ht
      rw [show X i-x = -(x-X i) by ring,show X i-(x-2*T) = -(x-X i-2*T) by ring,
        complement,complement]
      linarith only [he]
    next hi =>
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (range_pos _).le)).trans
          (sub_nonneg.mpr (prob_anti (by linarith)))
  have he := hasSum_le hs (((cutoff_sum j).sub (mean_sum hx x)).mul_left _)
    ((mean_sum hx x).sub (mean_sum hx _))
  have hh := mean_period hx hr (x-2*T)
  rw [sub_add_cancel] at hh
  by_contra! hk
  nlinarith only [he,hh,mul_pos (by positivity : 0 < 2*(n:ℝ)+1) (sub_pos.mpr hk)]

end Terminal

end
end HeatKernel.FirstFoot
