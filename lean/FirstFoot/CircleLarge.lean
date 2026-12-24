/-
Initialization of the descent in the period. A sufficiently distant
first image gives strict convexity even a little beyond the midpoint.
Reflection then forces strict decrease on the half period.
-/
import FirstFoot.CircleSecant

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

structure Compared (T : ℝ) : Prop where
  strict : StrictAntiOn (K T 1) (Icc 0 T)
  slopes : ∀ x y z, 0 ≤ x → x < y → y < z → z ≤ T →
    sec (K T 1) y z < sec (K T 1) x y

variable {T x y z : ℝ}

theorem sec_sum (ht : 0 < T) (hx : 0 ≤ x) (hxy : x < y) :
    HasSum (fun j : ℕ => sec (imagePair (step T j)) x y) (sec (K T 1) x y - 1) := by
  have h := ((pair_K at_one ht x).sub (pair_K at_one ht y)).div_const (k 1 x-k 1 y)
  rw [show K T 1 x-k 1 x-(K T 1 y-k 1 y) = K T 1 x-K T 1 y-(k 1 x-k 1 y) by ring,
    sub_div, div_self (sub_pos.mpr (k_strict at_one hx hxy)).ne'] at h
  exact h

theorem distant (ht : 20 ≤ T) (hz : 0 ≤ z) (hz' : z ≤ 3*T/2) (j : ℕ) :
    5*cosh z ≤ cosh (step T j) := by
  have ht0 : 0 < T := by linarith
  have hh : 5 ≤ cosh (T/2) := by
    rw [cosh_eq]
    linarith only [add_one_le_exp (T/2), exp_pos (-(T/2)), ht]
  calc
    _ ≤ cosh (T/2)*cosh z := mul_le_mul_of_nonneg_right hh (cosh_pos _).le
    _ ≤ cosh (T/2+z) := by
      rw [cosh_add]
      exact le_add_of_nonneg_right (mul_nonneg (sinh_nonneg_iff.mpr (by positivity))
        (sinh_nonneg_iff.mpr hz))
    _ ≤ _ := by
      rw [cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ T/2+z),
        abs_of_pos (step_pos ht0 j)]
      linarith only [hz',step_ge ht0 j]

theorem large_sec (ht : 20 ≤ T) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hz : z ≤ 3*T/2) :
    sec (K T 1) y z < sec (K T 1) x y := by
  have ht0 : 0 < T := by linarith
  have h (j : ℕ) := image_sec_lt hx hxy hyz (distant ht (by linarith) hz j)
  have h1 := sec_sum ht0 (hx.trans hxy.le) hyz
  have h2 := sec_sum ht0 hx hxy
  have hs := h1.summable.tsum_lt_tsum (fun j => (h j).le) (h 0) h2.summable
  rw [h1.tsum_eq, h2.tsum_eq] at hs
  linarith

private theorem large_end (ht : 20 ≤ T) (hx : T/2 ≤ x) (hx' : x < T) :
    K T 1 T < K T 1 x := by
  have h0 : 0 ≤ x := by linarith
  have h1 : T < 2*T-x := by linarith
  have h := large_sec ht h0 hx' h1 (by linarith)
  by_contra! hn
  have ha : sec (K T 1) x T ≤ 0 :=
    le_of_not_gt (fun hh => hn.not_gt ((sec_pos h0 hx').mp hh))
  have hb : 0 ≤ sec (K T 1) T (2*T-x) := by
    rw [sec, K_reflect]
    exact div_nonneg (sub_nonneg.mpr hn)
      (sub_pos.mpr (k_strict at_one (by linarith) h1)).le
  linarith

theorem large_compared (ht : 20 ≤ T) : Compared T := by
  refine ⟨?_, fun _ _ _ hx hxy hyz hz => large_sec ht hx hxy hyz (by linarith)⟩
  intro x hx y hy hxy
  rcases hy.2.eq_or_lt with he | he
  · subst y
    let u := (max x (T/2)+T)/2
    have hu : max x (T/2) < T := max_lt hxy (by linarith)
    have hxu : x < u := by unfold u; linarith [le_max_left x (T/2)]
    have hut : u < T := by unfold u; linarith
    have hl := large_end ht (show T/2 ≤ u by unfold u; linarith [le_max_right x (T/2)]) hut
    have hz := (sec_pos (hx.1.trans hxu.le) hut).mpr hl
    exact hl.trans ((sec_pos hx.1 hxu).mp
      (hz.trans (large_sec ht hx.1 hxu hut (by linarith))))
  · let u := (max y (T/2)+T)/2
    have hu : max y (T/2) < T := max_lt he (by linarith)
    have hyu : y < u := by unfold u; linarith [le_max_left y (T/2)]
    have hut : u < T := by unfold u; linarith
    have hl := large_end ht (show T/2 ≤ u by unfold u; linarith [le_max_right y (T/2)]) hut
    have hz := (sec_pos (hy.1.trans hyu.le) hut).mpr hl
    exact (sec_pos hx.1 hxy).mp (hz.trans
      ((large_sec ht hy.1 hyu hut (by linarith)).trans (large_sec ht hx.1 hxy hyu (by linarith))))

end
end HeatKernel.FirstFoot.Circle
