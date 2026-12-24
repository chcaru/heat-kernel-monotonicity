/-
Bound the correction for the pair 0,3 in one period. The two terms
incident to label 3 have a favorable sum by the same reflection
inequality used for the ordinary blocks.
-/
import FirstFoot.Ordered

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

theorem wrapped_le_line {K : ℝ → ℝ} {T y : ℝ} (hk : Interaction K)
    (hy : 0 < y) (hp : y < 2*T)
    (hs : Summable fun j : ℤ => K (y+j*(2*T))) :
    wrapped T K y ≤ K y := by
  have hstep (k : ℤ) (h : 0 < k) :
      K (y+k*(2*T)) + K (y+↑(-k)*(2*T)) ≤ 0 := by
    have hk1 := show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)
    have hd : y < k*(2*T) :=
      hp.trans_le (le_mul_of_one_le_left (hy.trans hp).le hk1)
    rw [Int.cast_neg, show y + -(k:ℝ)*(2*T) = -(k*(2*T)-y) by ring, hk.odd]
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (hk.anti (sub_pos.mpr hd) (show 0 < y+k*(2*T) by linarith) (by linarith))
  have hall (k : ℤ) : K (y+k*(2*T)) + K (y+↑(-k)*(2*T)) ≤
      if k = 0 then K y + K y else 0 := by
    rcases lt_trichotomy k 0 with h|h|h
    · rw [if_neg h.ne, add_comm]
      simpa only [neg_neg] using hstep (-k) (neg_pos.mpr h)
    · simp [h]
    · rw [if_neg h.ne']
      exact hstep k h
  have hh := hasSum_le hall (hs.hasSum.add ((Equiv.neg ℤ).hasSum_iff.mpr hs.hasSum))
    (hasSum_ite_eq (0:ℤ) (K y + K y))
  unfold wrapped
  linarith only [hh]

theorem bose_double {x : ℝ} (hx : 0 < x) : bose (x+x) ≤ bose x / 2 := by
  have h0 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h1 := sub_pos.mpr (one_lt_exp_iff.mpr (add_pos hx hx))
  unfold bose
  field_simp
  rw [mul_add x, mul_one, exp_add]
  linarith only [sq_nonneg (exp x-1)]

theorem coth_bose {x : ℝ} (hx : 0 < x) :
    cosh (x/2) / sinh (x/2) = 1 + 2*bose x := by
  have hs : 0 < sinh (x/2) := by positivity
  have he : 0 < exp x-1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  unfold bose
  field_simp
  have h : (cosh (x/2)-sinh (x/2))*exp x = cosh (x/2)+sinh (x/2) := by
    rw [cosh_add_sinh, cosh_sub_sinh, ← exp_add, show -(x/2)+x = x/2 by ring]
  linarith only [h]

namespace PeriodRow

variable {T : ℝ} {X H : ℤ → ℝ}

theorem four_pair (hr : PeriodRow 4 T X) (h : Field signedBose X H)
    (ho : OuterGaps X) (hl : spanGap 4 X ≤ gap X) :
    H 0 + H 3 ≤ 3/2 * bose (spanGap 4 X) := by
  have hb (i : ℤ) (hi : 0 < i) (hi' : i < 4) :
      -bose (X i-X 0) ≤ wrapped T signedBose (X 4-X i) := by
    have hx := sub_pos.mpr (hr.strict hi)
    have he : X 4 = X 0+2*T := by simpa using hr.shift 0
    have hc := hr.strict hi'
    have ht := wrapped_le_line boseInteraction hx (show X i-X 0 < 2*T by linarith)
      (h.series hr 0 i)
    rw [signedBose_pos hx] at ht
    rw [he, show X 0+2*T-X i = -(X i-X 0)+2*T by ring, wrapped_shift, wrapped_neg boseInteraction]
    exact neg_le_neg ht
  have hcmp : 0 ≤ wrapped T signedBose (X 3-X 1) + wrapped T signedBose (X 3-X 2) := by
    have hc := h.compare boseInteraction hr (k := 1) (l := 3) (k' := 2) (l' := 3)
      (s := 1) (by decide) (by decide) (by decide) (by decide) (by
        norm_num
        have hm := hr.end_one
        have hn := hr.end_two
        norm_num at hm hn
        linarith only [ho.last, hm, hn, hr.strict (by decide : (0:ℤ) < 1)])
    simpa using hc
  have hq := h.across boseInteraction hr (by decide : 1 ≤ 3) (by decide)
  have ht := h.total boseInteraction hr
  have hs := hr.span_pos
  have h1 := bose_anti hs hr.gap_pos hl
  have h2 := (bose_anti (add_pos hs hs) (sub_pos.mpr (hr.strict (by decide : (0:ℤ) < 2)))
    (by norm_num [spanGap,gap] at hl ⊢; linarith)).trans (bose_double hs)
  norm_num [sum_Ico_eq_sum_range, sum_range_succ, gap] at hq ht h1
  linarith only [hq, ht, hcmp, h1, h2, hb 1 (by decide) (by decide), hb 2 (by decide) (by decide)]

end PeriodRow

end
end HeatKernel.FirstFoot
