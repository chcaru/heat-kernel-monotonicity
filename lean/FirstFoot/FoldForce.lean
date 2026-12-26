/-
Compare accelerations at a largest reversed pair of centers or an ordered tie.
The reflection of an outside source is chosen about 0 or T in radius space.
This avoids projecting the configuration or extending the force at collisions.
-/
import FirstFoot.FoldCoordinates

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

structure Reversal (n : ℕ) (X : ℤ → ℝ) (a i j : ℤ) : Prop where
  inner : i ∈ representatives n a
  outer : j ∈ representatives n a
  lt : i < j
  gap : pairCenter X a i ≤ pairCenter X a j
  left : ∀ k ∈ representatives n a, k ≤ j → pairCenter X a i ≤ pairCenter X a k
  right : ∀ k ∈ representatives n a, i ≤ k → pairCenter X a k ≤ pairCenter X a j

/-- On the upper side of the violation, pair across the opposite radius. -/
def mate (n : ℕ) (X : ℤ → ℝ) (a j k : ℤ) :=
  if pairCenter X a j < pairCenter X a k then a-k+n else a-k

variable {n : ℕ} {T : ℝ} {X F : ℤ → ℝ} {a i j k : ℤ}

theorem OrderedLift.mate_center (hr : OrderedLift n T X) (a j k : ℤ) :
    pairCenter X a (mate n X a j k) = pairCenter X a k := by
  unfold mate
  split <;> simp only [hr.center_shift, center_reflect]

theorem OrderedLift.mate_involution (hr : OrderedLift n T X) (a j : ℤ) :
    Function.Involutive (mate n X a j) := by
  intro k
  rw [mate, hr.mate_center]
  unfold mate
  split <;> ring

namespace Reversal

theorem low (h : Reversal n X a i j) (hk : pairCenter X a k < pairCenter X a i) :
    j < k ∨ j < a-k := by
  by_contra! he
  have hj := mem_reps.mp h.outer
  rcases le_total a (2*k) with ha|ha
  · exact hk.not_ge (h.left k (mem_reps.mpr (by omega)) he.1)
  · have := h.left (a-k) (mem_reps.mpr (by omega)) he.2
    rw [center_reflect] at this
    exact hk.not_ge this

theorem high (h : Reversal n X a i j) (hr : OrderedLift n T X)
    (hk : pairCenter X a j < pairCenter X a k) :
    k < i ∨ a-k+n < i := by
  by_contra! he
  have hi := mem_reps.mp h.inner
  rcases le_total (2*k) (a+n) with ha|ha
  · exact hk.not_ge (h.right k (mem_reps.mpr (by omega)) he.1)
  · have := h.right (a-k+n) (mem_reps.mpr (by omega)) he.2
    rw [hr.center_shift, center_reflect] at this
    exact hk.not_ge this

theorem low_pair (h : Reversal n X a i j) (hr : OrderedLift n T X)
    (hk : pairCenter X a k < pairCenter X a i) :
    pull X a i k + pull X a i (a-k) < pull X a j k + pull X a j (a-k) := by
  have hx : pairCenter X a j - pairCenter X a k <
      |pairRadius X a k| - pairRadius X a j := by
    have hd (l : ℤ) (hl : j < l) :
        pairCenter X a j - pairCenter X a l < pairRadius X a l - pairRadius X a j := by
      have he := hr.separate a hl.ne
      rw [abs_of_pos (sub_pos.mpr (hr.radius_strict a hl))] at he
      exact (le_abs_self _).trans_lt he
    rcases h.low hk with h1 | h1
    · linarith only [hd k h1, le_abs_self (pairRadius X a k)]
    · have := hd (a-k) h1
      rw [radius_reflect, center_reflect] at this
      linarith only [this, neg_le_abs (pairRadius X a k)]
  have hp := response_pair_strict (sub_pos.mpr hk) (show pairCenter X a i-pairCenter X a k ≤ pairCenter X a j-pairCenter X a k by linarith only [h.gap])
    (hr.radius_mem h.inner).1 (hr.radius_strict a h.lt) hx
  unfold pull
  rw [center_reflect, radius_reflect,
    show -pairRadius X a k-pairRadius X a i = -(pairRadius X a k+pairRadius X a i) by ring,
    show -pairRadius X a k-pairRadius X a j = -(pairRadius X a k+pairRadius X a j) by ring,
    response_even, response_even]
  exact hp

theorem high_pair (h : Reversal n X a i j) (hr : OrderedLift n T X)
    (hk : pairCenter X a j < pairCenter X a k) :
    pull X a i k + pull X a i (a-k+n) < pull X a j k + pull X a j (a-k+n) := by
  have hx : pairCenter X a k - pairCenter X a i <
      |T-pairRadius X a k| - (T-pairRadius X a i) := by
    have hd (l : ℤ) (hl : l < i) :
        pairCenter X a l - pairCenter X a i < pairRadius X a i - pairRadius X a l := by
      have he := hr.separate a hl.ne
      rw [abs_of_pos (sub_pos.mpr (hr.radius_strict a hl))] at he
      exact (le_abs_self _).trans_lt he
    rcases h.high hr hk with h1 | h1
    · linarith only [hd k h1, le_abs_self (T-pairRadius X a k)]
    · have := hd (a-k+n) h1
      rw [hr.center_shift, hr.radius_shift, radius_reflect, center_reflect] at this
      linarith only [this, neg_le_abs (T-pairRadius X a k)]
  have hp := response_pair_strict (sub_pos.mpr hk)
    (show pairCenter X a k-pairCenter X a j ≤ pairCenter X a k-pairCenter X a i by
      linarith only [h.gap]) (sub_nonneg.mpr (hr.radius_mem h.outer).2)
    (sub_lt_sub_left (hr.radius_strict a h.lt) T) hx
  have he (l : ℤ) :
      pull X a l k + pull X a l (a-k+n) =
        -(response (pairCenter X a k-pairCenter X a l)
            (T-pairRadius X a k-(T-pairRadius X a l)) +
          response (pairCenter X a k-pairCenter X a l)
            (T-pairRadius X a k+(T-pairRadius X a l))) := by
    unfold pull
    rw [hr.center_shift, hr.radius_shift, center_reflect, radius_reflect,
      show pairCenter X a l-pairCenter X a k = -(pairCenter X a k-pairCenter X a l) by ring,
      response_odd, response_odd, neg_add,
      show T-pairRadius X a k-(T-pairRadius X a l) = -(pairRadius X a k-pairRadius X a l) by ring,
      response_even,
      show T-pairRadius X a k+(T-pairRadius X a l) =
        -pairRadius X a k + 2*T - pairRadius X a l by ring]
  rw [he, he]
  exact neg_lt_neg hp

theorem point (h : Reversal n X a i j) (hr : OrderedLift n T X) (k : ℤ) :
    pull X a i k + pull X a i (mate n X a j k) ≤
      pull X a j k + pull X a j (mate n X a j k) := by
  rcases lt_or_ge (pairCenter X a j) (pairCenter X a k) with hk | hk
  · rw [mate, if_pos hk]
    exact (h.high_pair hr hk).le
  rcases lt_or_ge (pairCenter X a k) (pairCenter X a i) with hi | hi
  · rw [mate, if_neg hk.not_gt]
    exact (h.low_pair hr hi).le
  exact (add_nonpos (hr.pull_nonpos hi)
    (hr.pull_nonpos (hi.trans (hr.mate_center a j k).ge))).trans
      (add_nonneg (hr.pull_nonneg hk) (hr.pull_nonneg ((hr.mate_center a j k).le.trans hk)))

/-- Acceleration of a largest violation of the reflected order. -/
theorem force (h : Reversal n X a i j) (hr : OrderedLift n T X) (hf : ForceLaw X F) :
    pairCenter F a i ≤ pairCenter F a j := by
  let e := (hr.mate_involution a j).toPerm
  have hs (l : ℤ) := (hf.center a l).add (e.hasSum_iff.mpr (hf.center a l))
  have hv := hasSum_le (fun k => h.point hr k) (hs i) (hs j)
  linarith

end Reversal

end
end HeatKernel.FirstFoot
