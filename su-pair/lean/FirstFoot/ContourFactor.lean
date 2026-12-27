/-
The inverse of one linear factor on the common coefficient circle.
-/
import FirstFoot.ContourSeries
import FirstFoot.ContourPole

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

open Laurent

def fill (X : ℤ → ℝ) (c : ℝ) (i k : ℤ) :=
  tail X c i k + if k = 0 then stepOne i else 0

variable {n : ℕ} {T c : ℝ} {X : ℤ → ℝ}

theorem fill_sum (hr : OrderedLift n T X) (hi : Inside X c) (i : ℤ) :
    Summable (fill X c i) :=
  (tail_sum hr hi i).add (hasSum_ite_eq (0:ℤ) (stepOne i)).summable

theorem fill_step (X : ℤ → ℝ) (c : ℝ) (i k : ℤ) :
    fill X c i k = root X c i * fill X c i (k-1) + if k = 0 then 1 else 0 := by
  rw [fill,fill,tail_step]
  by_cases hk : k = 1
  · subst k
    norm_num
    ring
  rw [if_neg hk,if_neg (show k-1 ≠ 0 by omega)]
  split <;> ring

theorem twist_step {a : ℤ → ℝ} {r : ℝ}
    (ha : ∀ k, a k = r*a (k-1)+if k=0 then 1 else 0) (k : ℤ) :
    twist a k = -r*twist a (k-1)+if k=0 then 1 else 0 := by
  have hs : (-1:ℝ)^k.natAbs = -((-1:ℝ)^(k-1).natAbs) := by
    have h := sign_add (k-1) 1
    simpa using h
  rw [twist,twist,ha k,hs]
  by_cases hk : k = 0
  · subst k
    norm_num
  rw [if_neg hk]
  ring

theorem one_step {a : ℤ → ℝ} {r : ℝ} (ha : Summable a)
    (hr : ∀ k, a k = -r*a (k-1)+if k=0 then 1 else 0) (t : ℝ) :
    fourier a t = (1 + (r:ℂ) * tone t 1)⁻¹ := by
  have h := modes ha t
  have hs := (Equiv.subRight (1:ℤ)).hasSum_iff.mpr h
  have he : fourier a t = -((r:ℂ) * tone t 1)*fourier a t + 1 := by
    refine h.unique (((hs.mul_left (-((r:ℂ) * tone t 1))).add
      (hasSum_ite_eq (0:ℤ) (1:ℂ))).congr_fun fun k => ?_)
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [hr k,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
    have eq : tone t k = tone t (k-1) * tone t 1 := by rw [← tone_add,sub_add_cancel]
    rw [add_mul,eq]
    have h0 : ((if k = 0 then (1:ℝ) else 0 : ℝ) : ℂ) * (tone t (k-1)*tone t 1) =
        if k = 0 then (1:ℂ) else 0 := by
      rw [← eq]
      by_cases he : k = 0 <;> simp [he]
    rw [h0]
    ring
  have hp : fourier a t * (1 + (r:ℂ)*tone t 1) = 1 := by linear_combination he
  have hn := right_ne_zero_of_mul_eq_one hp
  rw [← one_div,eq_div_iff hn]
  exact hp

theorem fill_value (hr : OrderedLift n T X) (hi : Inside X c) (i : ℤ) (t : ℝ) :
    fourier (twist (fill X c i)) t = phi (X i) (pt c t) := by
  rw [one_step (twist_sum (fill_sum hr hi i)) (twist_step (fill_step X c i)),phi,root,tone,
    Complex.ofReal_exp,← Complex.exp_add]
  simp [pt]
  congr 3
  ring

theorem fill_ct {B : ℤ → ℝ} (hB : B 0 = 0) (X : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    ct (fill X c i) B = ct (tail X c i) B := by
  unfold ct conv
  refine tsum_congr fun k => ?_
  rcases eq_or_ne k 0 with hk|hk
  · simp [hk,hB]
  simp [fill,hk]

end Contour

end
end HeatKernel.FirstFoot
