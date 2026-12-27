/-
Secant slopes relative to the line kernel. A distant symmetric pair of
images is strictly convex in that kernel, by a rational factorization.
-/
import FirstFoot.CircleSquare

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def sec (f : ℝ → ℝ) (x y : ℝ) := (f x-f y)/(k 1 x-k 1 y)

theorem k_strict {c x y : ℝ} (hc : Valid c) (hx : 0 ≤ x) (hxy : x < y) :
    k c y < k c x := by
  apply one_div_lt_one_div_of_lt (hc.denom _)
  gcongr
  rw [cosh_lt_cosh, abs_of_nonneg hx, abs_of_pos (hx.trans_lt hxy)]
  exact hxy

theorem sec_pos {f : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    0 < sec f x y ↔ f y < f x := by
  rw [sec, lt_div_iff₀ (sub_pos.mpr (k_strict at_one hx hxy)), zero_mul, sub_pos]

def imagePair (d x : ℝ) := k 1 (x+d)+k 1 (x-d)

theorem image_closed (d x : ℝ) :
    imagePair d x = 2*(cosh d*cosh x+1)/(cosh d+cosh x)^2 := by
  have he : (cosh (x+d)+1)*(cosh (x-d)+1) = (cosh d+cosh x)^2 := by
    rw [cosh_add, cosh_sub]
    linear_combination -(sinh d)^2 * (sinh_sq x) - (cosh x^2-1) * (sinh_sq d)
  unfold imagePair k
  rw [div_add_div _ _ (at_one.denom (x+d)).ne' (at_one.denom (x-d)).ne', he, cosh_add, cosh_sub]
  ring

private def pairRational (a t : ℝ) := 2*t*(a+1-a*t)/(1+a*t)^2
private def weight (a t : ℝ) := 1/(1+a*t)

private theorem image_rational (d x : ℝ) :
    imagePair d x = pairRational (cosh d-1) (k 1 x) := by
  rw [image_closed, pairRational, k]
  have he : 1+(cosh d-1)*(1/(cosh x+1)) = (cosh d+cosh x)/(cosh x+1) := by
    field_simp
    ring
  rw [he]
  field_simp
  ring

private theorem sec_rational {a t v : ℝ} (ha : 0 < a)
    (hv : 0 < v) (h : v < t) :
    (pairRational a t - pairRational a v)/(t-v) =
      -2 * weight a t * weight a v * (a+3-(a+2)*(weight a t + weight a v)) := by
  have ht := hv.trans h
  rw [div_eq_iff (sub_pos.mpr h).ne']
  unfold weight pairRational
  field_simp
  ring

private theorem sec_rational_lt {a t v w : ℝ} (ha : 0 < a)
    (hw : 0 < w) (h1 : v < t) (h2 : w < v) (hl : 2 ≤ a*w) :
    (pairRational a v - pairRational a w)/(v-w) <
    (pairRational a t - pairRational a v)/(t-v) := by
  rw [sec_rational ha hw h2, sec_rational ha (hw.trans h2) h1]
  have hv : 0 < weight a v := by have := hw.trans h2; unfold weight; positivity
  have hlt : weight a t < weight a w := by
    exact one_div_lt_one_div_of_lt (by positivity) (by gcongr; exact h2.trans h1)
  have hle (z : ℝ) (hz : w ≤ z) : weight a z ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hl, mul_le_mul_of_nonneg_left hz ha.le])
  have hs : weight a t + weight a v + weight a w ≤ 1 := by
    linarith only [hle t (h2.trans h1).le, hle v h2.le, hle w le_rfl]
  have hp : 0 < a+3-(a+2)*(weight a t + weight a v + weight a w) := by
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ a+2)]
  linarith only [mul_pos (mul_pos hv (sub_pos.mpr hlt)) hp]

theorem image_sec_lt {d x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hd : 5*cosh z ≤ cosh d) :
    sec (imagePair d) y z < sec (imagePair d) x y := by
  have ha : 0 < cosh d-1 := by linarith only [hd, one_le_cosh z]
  have hl : 2 ≤ (cosh d-1)*k 1 z := by
    rw [k, ← mul_div_assoc, mul_one, le_div_iff₀ (at_one.denom z)]
    linarith only [hd, one_le_cosh z]
  unfold sec
  simp only [image_rational]
  exact sec_rational_lt ha (at_one.pos z) (k_strict at_one hx hxy)
    (k_strict at_one (hx.trans_lt hxy).le hyz) hl

end
end HeatKernel.FirstFoot.Circle
