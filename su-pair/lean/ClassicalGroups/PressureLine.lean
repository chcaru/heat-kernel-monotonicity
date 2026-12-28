/-
Blend two valid upper bounds at the forward neighbor and test a tangent line to a quadratic.
-/
import ClassicalGroups.ForwardGap

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {A a q D U x y c v i w h z : ℝ}

structure Charges (n : ℕ) (t c v i w : ℝ) : Prop where
  slope : share n*rate (n+1) t ≤ c
  next : credit n t ≤ v
  prev : i ≤ debit n t
  enough : Sufficient n t w
  pos : 0 ≤ w

structure Valid (A a D x y c v i w h z : ℝ) : Prop where
  high : 1 ≤ a
  loss : D ≤ a*x
  base : 0 ≤ h
  mix : z ∈ Set.Icc (0:ℝ) 1
  residual : w+(1-z)*v-z*c-i ≤ h
  slope : z*c*(1-y)*(A-2-2*(A-1)*x) ≤ h*a
  margin : h*(1-a*x)+z*c*(1-y)*fan A x < (1-D)*w

theorem mix_bound (hn : 2 ≤ n) (ht : 0 < t) (ha : rate n t ≤ A) (hy : y ≤ gap (n-1) t)
    (hc : Charges n t c v i w) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hh : w+(1-z)*v-z*c-i ≤ h) :
    w*fraction n t + pressure n t ≤ h*fraction n t+z*c*(1-y)*fan A (gap n t) := by
  have hp := (fraction_pos (by omega : 0 < n) ht).le
  have he := forward_gap hn ht ha hy hc.slope
  rw [payment_eq hn t]
  linarith only [mul_le_mul_of_nonneg_left he hz.1,
    mul_le_mul_of_nonneg_left hc.next (mul_nonneg hp (sub_nonneg.mpr hz.2)),
    mul_le_mul_of_nonneg_left hc.prev hp,mul_le_mul_of_nonneg_right hh hp]

theorem Valid.negative (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (hs : Sharp n t A a q D U) (hx : x ≤ gap n t) (hy : y ≤ gap (n-1) t)
    (hc : Charges n t c v i w) (test : Valid A a D x y c v i w h z) :
    deriv (ShortTime.F b) t < 0 := by
  have hp := Fin.pos b
  have H := test.high.trans (hs.lo.trans hs.hi)
  have h1 : a*gap n t ≤ 1-fraction n t :=
    (mul_le_mul_of_nonneg_right hs.lo (gap_range hp ht).1.le).trans (secant_down hp ht)
  have h2 := mul_le_mul_of_nonneg_left hx hs.pos
  apply insufficient hn b ht hs test.high (test.loss.trans (h2.trans h1)) hc.pos hc.enough
  have hu : 0 ≤ c := (mul_nonneg (share_nonneg hn) (rate_pos (by omega) ht).le).trans hc.slope
  have hv : 0 ≤ z*c*(1-y) := mul_nonneg (mul_nonneg test.mix.1 hu)
    (sub_nonneg.mpr (hy.trans (gap_range (by omega) ht).2.le))
  have hf := mix_bound hn ht hs.hi hy hc test.mix test.residual
  have hg := mul_nonneg (mul_nonneg hv (sub_nonneg.mpr H)) (sq_nonneg (gap n t-x))
  have hd := mul_le_mul_of_nonneg_right test.slope (sub_nonneg.mpr hx)
  have hm := test.margin
  unfold fan at hf hm
  linarith only [hf,hg,hd,hm,mul_le_mul_of_nonneg_left h1 test.base]
end
end HeatKernel.FirstFoot.Ensemble
