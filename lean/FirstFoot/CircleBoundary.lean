/-
Comparison with the two boundary kernels. At parameter −1 the site
at zero is singular, so use the periodization only away from it.
-/
import FirstFoot.CircleLikelihood
import FirstFoot.CircleShape

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {x y a T c : ℝ}

theorem upper_line (a x : ℝ) :
    k 1 (x+a)+k 1 (x-a) ≤ 2*cosh a*k 1 x := by
  rw [← imagePair, image_closed, k]
  field_simp
  have h1 := sub_nonneg.mpr (one_le_cosh a)
  have h2 : 0 < cosh a^2+cosh a+1+(2*cosh a+1)*cosh x := by positivity
  linarith only [mul_nonneg h1 h2.le]

theorem singular_denom {x : ℝ} (hx : x ≠ 0) : 0 < cosh x + -1 := by
  linarith only [one_lt_cosh.mpr hx]

theorem lower_formula (ha : 0 ≤ a) (hx : a < |x|) :
    k (-1) (x+a)+k (-1) (x-a) = 2*(cosh a*cosh x-1)/(cosh x-cosh a)^2 := by
  have h1 : x+a ≠ 0 := by
    intro h
    rw [show x = -a by linarith, abs_neg, abs_of_nonneg ha] at hx
    exact hx.false
  have h2 : x-a ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, abs_of_nonneg ha] at hx
    exact hx.false
  have he : (cosh (x+a)+ -1)*(cosh (x-a)+ -1) = (cosh x-cosh a)^2 := by
    rw [cosh_add, cosh_sub]
    linear_combination -(sinh a)^2 * (sinh_sq x) - (cosh x^2-1) * (sinh_sq a)
  unfold k
  rw [div_add_div _ _ (singular_denom h1).ne' (singular_denom h2).ne', he, cosh_add, cosh_sub]
  ring

theorem lower_line (hc : Valid c) (ha : 0 ≤ a) (hx : a < |x|) :
    2*cosh a*k c x ≤ k (-1) (x+a)+k (-1) (x-a) := by
  have hu : cosh a < cosh x := cosh_lt_cosh.mpr (by rw [abs_of_nonneg ha]; exact hx)
  have hu0 : 0 < cosh x-1 := sub_pos.mpr ((one_le_cosh a).trans_lt hu)
  have h1 := sub_nonneg.mpr (one_le_cosh a)
  have h2 : 0 ≤ (2*cosh a+1)*(cosh x-cosh a)+(cosh a^2-1) := by
    rw [← sinh_sq]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu.le)) (sq_nonneg _)
  rw [lower_formula ha hx]
  refine le_trans (b := 2*cosh a*(1/(cosh x-1))) (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hu0 (by linarith only [hc.1])) (by positivity)) ?_
  have hd := sub_pos.mpr hu
  field_simp
  linarith only [mul_nonneg h1 h2]

theorem singular_sum (ht : 0 < T) (hx : 0 < x) (hx' : x < 2*T) :
    HasSum (fun j : ℤ => k (-1) (x+j*(2*T))) (K T (-1) x) := by
  let d := min x (2*T-x)
  have hd : 0 < d := lt_min hx (sub_pos.mpr hx')
  have h1 : 0 < cosh d-1 := sub_pos.mpr (one_lt_cosh.mpr hd.ne')
  have hm (j : ℤ) : cosh d ≤ cosh (x+j*(2*T)) := by
    rw [cosh_le_cosh, abs_of_pos hd]
    exact away ht (min_le_left _ _) (by linarith only [show d ≤ 2*T-x from min_le_right _ _]) j
  have h2 (j : ℤ) : 0 < cosh (x+j*(2*T)) + -1 := by linarith only [h1,hm j]
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun j => (one_div_pos.mpr (h2 j)).le) ?_
    ((at_one.series ht x).mul_left ((cosh d+1)/(cosh d-1)))
  intro j
  have h3 := h2 j
  rw [k,k, div_mul_div_comm, div_le_div_iff₀ h3 (mul_pos h1 (at_one.denom _))]
  linarith only [hm j]

theorem J_pos (ht : 0 < T) (a x : ℝ) : 0 < J T 1 a x :=
  add_pos (at_one.Kpos ht _) (at_one.Kpos ht _)

theorem upper (hc : Valid c) (ht : 0 < T) (a x : ℝ) :
    J T 1 a x ≤ 2*cosh a*K T c x := by
  refine hasSum_le ?_ ((at_one.sum ht (x+a)).add (at_one.sum ht (x-a)))
    ((hc.sum ht x).mul_left _)
  intro j
  rw [show x+a+j*(2*T) = x+j*(2*T)+a by ring, show x-a+j*(2*T) = x+j*(2*T)-a by ring]
  exact (upper_line a _).trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (hc.denom _) (add_le_add le_rfl hc.2)) (by positivity))

theorem lower (hc : Valid c) (ht : 0 < T) (ha : 0 ≤ a) (hx : a < x) (hx' : x ≤ T) :
    2*cosh a*K T c x ≤ J T (-1) a x := by
  refine hasSum_le ?_ ((hc.sum ht x).mul_left _)
    ((singular_sum ht (by linarith : 0 < x+a) (by linarith)).add
      (singular_sum ht (by linarith : 0 < x-a) (by linarith)))
  intro j
  rw [show x+a+j*(2*T) = x+j*(2*T)+a by ring, show x-a+j*(2*T) = x+j*(2*T)-a by ring]
  exact lower_line hc ha (hx.trans_le (away ht le_rfl (by linarith) j))

theorem Valid.phase_ratio (hc : Valid c) (ht : 0 < T) (ha : 0 ≤ a) (ha' : a ≤ T) :
    AntitoneOn (fun t => K T c t/J T 1 a t) (Icc 0 T) := by
  intro x hx y hy hxy
  have h1 := hc.shape ht hx.1 hxy hy.2
  have h2 := J_likelihood ht ha ha' hx hy hxy
  have h3 := div_le_div₀ (div_pos (hc.Kpos ht x) (at_one.Kpos ht x)).le h1
    (div_pos (J_pos ht a x) (at_one.Kpos ht x)) h2
  have he (t : ℝ) : (K T c t/K T 1 t)/(J T 1 a t/K T 1 t) = K T c t/J T 1 a t := by
    rw [div_div_div_cancel_right₀ (at_one.Kpos ht t).ne']
  exact (he y).symm.le.trans (h3.trans (he x).le)

end
end HeatKernel.FirstFoot.Circle
