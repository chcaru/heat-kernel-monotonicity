/-
The two Weyl denominators are sums of sines of waves with a common
frequency. The factored form gives their signs on the closed cell.
-/
import SmallRanks.Gauge

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

def low (x y : ℝ) := (x-3*y)/2
def high (x y : ℝ) := (x+3*y)/2

def two : Scalar := fun t x _ => exp (-(1/2)*t) * sin x
def three : Scalar := fun t x y => exp (-2*t) * (sin x * sin (high x y) * sin (low x y))

variable {x y : ℝ}

theorem Flat.sine (u v : ℝ) :
    Flat (fun t x y => exp (-freq u v * t) * sin (u*x+v*y)) := by
  convert! Flat.tone (-Complex.I) u v using 1
  funext t x y
  rw [SmallRanks.tone,Complex.exp_add,mul_comm Complex.I,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,
    show -t*freq u v = -freq u v*t by ring]
  rw [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.neg_im,Complex.I_im,
    Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
  ring

theorem flat_two : Flat two := by
  unfold two
  simpa [freq] using Flat.sine 1 0

theorem flat_three : Flat three := by
  convert! (((Flat.sine 1 3).add (Flat.sine 1 (-3))).add
    ((Flat.sine 2 0).scale (-1))).scale (1/4) using 1
  funext t x y
  have he : 2*sin (high x y)*sin (low x y) = cos (3*y) - cos x := by
    have hh := cos_sub_cos (3*y) x
    rw [show (3*y+x)/2 = high x y by unfold high;ring,
      show (3*y-x)/2 = -low x y by unfold low;ring,sin_neg] at hh
    linarith
  norm_num [three,freq,show (1:ℝ)/2+9/6=2 by norm_num,
    show (4:ℝ)/2=2 by norm_num,neg_mul,← sub_eq_add_neg,sin_add,sin_sub,sin_two_mul]
  linear_combination exp (-(2*t))*sin x/2 * he

theorem inside.xpos (h : inside x y) : 0 < x := by linarith [h.1,abs_nonneg y]

theorem inside.sx (h : inside x y) : 0 < sin x := sin_pos_of_pos_of_lt_pi h.xpos h.2

theorem inside.sh (h : inside x y) : 0 < sin (high x y) := by
  unfold high
  exact sin_pos_of_pos_of_lt_pi (by linarith [h.1,neg_le_abs y])
    (by linarith [h.1,h.2,le_abs_self y])

theorem inside.sl (h : inside x y) : 0 < sin (low x y) := by
  unfold low
  exact sin_pos_of_pos_of_lt_pi (by linarith [h.1,le_abs_self y])
    (by linarith [h.1,h.2,neg_le_abs y])

theorem three_positive (t : ℝ) (h : inside x y) : 0 < three t x y :=
  mul_pos (exp_pos _) (mul_pos (mul_pos h.sx h.sh) h.sl)

theorem three_zero (t : ℝ) (h : 3*y = x ∨ x = π) : three t x y = 0 := by
  rcases h with h|h
  · simp [three,low,← h]
  simp [three,h]

theorem nonneg_cell {full : Bool} {E : Scalar}
    (p : ∀ t x y, inside x y → 0 < E t x y)
    (z : ∀ t x y, cell full x y → (3*y = x ∨ x = π) → E t x y = 0)
    (h : cell full x y) : 0 ≤ E 0 x y := by
  by_cases ha : 3*y = x
  · rw [z _ _ _ h (.inl ha)]
  by_cases hb : x = π
  · rw [z _ _ _ h (.inr hb)]
  exact (p _ _ _ (h.core ha hb)).le

theorem three_symm (t x y : ℝ) : three t x y = three t x (fold true y) := by
  rcases le_total 0 y with h|h
  · simp [fold,abs_of_nonneg h]
  simp [three,fold,abs_of_nonpos h,low,high,sub_eq_add_neg]
  ring

end
end HeatKernel.FirstFoot.SmallRanks
