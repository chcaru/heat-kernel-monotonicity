/-
A summable Lipschitz bound for the reflected force on separated arrays.
Only positive separations are used. The value of the force at zero
occurs only in a self-interaction and cancels.
-/
import FirstFoot.Separation
import FirstFoot.CircleSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def responseCoeff (d : ℝ) := 2+5/sinh (d/2)^2+3/sinh (d/2)^4

variable {d x y z b : ℝ}

theorem responseCoeff_pos (d : ℝ) : 0 < responseCoeff d := by
  unfold responseCoeff
  positivity

theorem stiffness_dominance (hd : 0 < d) (hx : d ≤ x) :
    stiffness x ≤ responseCoeff d * Circle.k 1 x := by
  have hx0 := hd.trans_le hx
  have hs : 0 < sinh (x/2) := by positivity
  have he : cosh x = 1 + 2*sinh (x/2)^2 := by
    have h := cosh_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_sq] at h
    linarith only [h]
  have hn : stiffness x * (cosh x+1) = responseCoeff x := by
    rw [he,stiffness,responseCoeff]
    field_simp
    ring
  rw [Circle.k,← mul_div_assoc,mul_one,le_div_iff₀ (Circle.at_one.denom _),hn]
  have hu : 0 < sinh (d/2) := by positivity
  have hle : sinh (d/2) ≤ sinh (x/2) := sinh_le_sinh.mpr (by linarith)
  unfold responseCoeff
  gcongr

theorem force_upper (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y) :
    force x-force y ≤ stiffness z * (y-x) := by
  rcases hy.eq_or_lt with rfl|h
  · simp
  have hx0 := hz.trans_le hx
  obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope force (fun u => -stiffness u) h
    (force_cont.mono (fun _ hv => hx0.trans_le hv.1)) (fun _ hv => force_deriv (hx0.trans hv.1))
  have he := (eq_div_iff (sub_pos.mpr h).ne').mp hd
  have hk : stiffness c ≤ stiffness z :=
    stiffness_anti hz (hx0.trans hc.1) (hx.trans hc.1.le)
  linarith only [he,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h.le)]

theorem response_upper (hz : 0 < z) (hb : 0 ≤ b) (hx : z ≤ |x|-b) :
    response b x ≤ stiffness z * (2*b) := by
  have h : response b x = response b |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,response_even]
  rw [h,response]
  have hi := force_upper hz hx (show |x|-b ≤ |x|+b by linarith)
  linarith only [hi]

theorem response_pos (hb : 0 < b) (hx : b < |x|) : 0 < response b x := by
  have h : response b x = response b |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,response_even]
  rw [h,response]
  have hy : |x|-b < |x|+b := by linarith
  exact lt_of_lt_of_le (mul_pos (stiffness_pos (by positivity)) (sub_pos.mpr hy))
    (force_difference (sub_pos.mpr hx) hy.le)

variable {X : ℤ → ℝ} {i k a : ℤ}

theorem Separated.response_gap (hs : Separated X d) (h : i ≠ k) (a : ℤ) :
    |(k:ℝ)-i| * d ≤ |pairRadius X a k-pairRadius X a i|-(pairCenter X a i-pairCenter X a k) := by
  unfold pairRadius pairCenter
  rcases lt_or_gt_of_ne h with hi|hi
  · rw [abs_of_pos (sub_pos.mpr (show (i:ℝ) < k by exact_mod_cast hi))]
    have he := hs i k hi.le
    linarith only [he,le_abs_self ((X k-X (a-k))/2-(X i-X (a-i))/2)]
  · rw [abs_of_neg (sub_neg.mpr (show (k:ℝ) < i by exact_mod_cast hi))]
    have he := hs (a-i) (a-k) (by omega)
    push_cast at he
    linarith only [he,neg_le_abs ((X k-X (a-k))/2-(X i-X (a-i))/2)]

theorem pull_swap (X : ℤ → ℝ) (a i k : ℤ) :
    -pull X a i k = pull X a k i := by
  rw [pull,pull,← response_odd,neg_sub,← response_even (pairCenter X a k-pairCenter X a i),
    neg_sub]

theorem Separated.pull_bound (hs : Separated X d) (hd : 0 < d)
    (h : pairCenter X a k ≤ pairCenter X a i) (hb : pairCenter X a i-pairCenter X a k ≤ b) :
    pull X a i k ≤ 2*b*responseCoeff d * Circle.k 1 (((k:ℝ)-i)*d) := by
  have hb0 := (sub_nonneg.mpr h).trans hb
  have hc := responseCoeff_pos d
  have hk := Circle.at_one.pos (((k:ℝ)-i)*d)
  by_cases he : i = k
  · subst k
    have h0 : pull X a i i = 0 := by simp [pull,response]
    rw [h0]
    exact mul_nonneg (by positivity) hk.le
  have hz : d ≤ |(k:ℝ)-i| * d := by
    apply le_mul_of_one_le_left hd.le
    rcases lt_or_gt_of_ne he with hi|hi
    · exact le_trans (by exact_mod_cast (show 1 ≤ k-i by omega)) (le_abs_self _)
    · exact le_trans (by exact_mod_cast (show 1 ≤ -(k-i) by omega)) (neg_le_abs _)
  have h1 := response_upper (hd.trans_le hz) (sub_nonneg.mpr h) (hs.response_gap he a)
  have h2 := stiffness_dominance hd hz
  have h3 : Circle.k 1 (|(k:ℝ)-i| * d) = Circle.k 1 (((k:ℝ)-i)*d) := by
    rw [← show |((k:ℝ)-i)*d| = |(k:ℝ)-i| * d by rw [abs_mul,abs_of_pos hd]]
    rw [Circle.k,Circle.k,cosh_abs]
  rw [h3] at h2
  exact h1.trans (by
    rw [mul_comm (stiffness _),mul_assoc (2*b)]
    exact mul_le_mul (by linarith) h2 (stiffness_pos (hd.trans_le hz)).le (by positivity))

end
end HeatKernel.FirstFoot
