/-
No subdivision of inverse time. The same acceleration estimate controls
the gap ratio, the gap difference, and the existence of an interior site.
-/
import FirstFoot.Motion

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n : ℕ} {edge : ℕ} (m : Motion n edge)

def OuterOrder : Prop := ∀ t, 0 < t → OuterGaps (m.X t)

/-- When the first gap exceeds the span, there are no sites strictly
inside that span. This is the n ≥ 5 assertion of Lemma 7.1. -/
theorem no_interior (ho : m.OuterOrder) {T : ℝ} (hT : 0 < T)
    (hw : spanGap n (m.X T) < gap (m.X T)) : n = 4 := by
  have hn := m.degree
  by_contra he
  have h5 : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
  have h := m.gap_bound 1 0 le_rfl (by
    intro t ht h
    rw [one_mul, add_zero] at h
    have hr := m.row t ht
    have hc := hr.acceleration (ho t ht) (m.law t ht) le_rfl
      (show 1*spanGap n (m.X t) ≤ gap (m.X t) by linarith)
    have hf := force_anti hr.span_pos hr.gap_pos h.le
    have hnf := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (by linarith : (4:ℝ) ≤ n))
    linarith only [hc, hf, hnf, mul_le_mul_of_nonneg_right h5 (force_pos hr.gap_pos).le,
      force_pos hr.gap_pos]) T hT
  linarith

variable (m4 : Motion 4)

theorem relative_bound (ho : m4.OuterOrder) {T : ℝ} (hT : 0 < T) :
    gap (m4.X T) ≤ 9*spanGap 4 (m4.X T)/8 := by
  have h := m4.gap_bound (9/8) 0 le_rfl (by
    intro t ht h
    rw [add_zero] at h
    have hr := m4.row t ht
    have hc := hr.acceleration (ho t ht) (m4.law t ht) (by norm_num) h.le
    have hf := force_scale hr.span_pos (by norm_num) h.le
    norm_num at hc hf
    linarith only [hc, hf, force_pos hr.gap_pos]) T hT
  linarith

theorem additive_bound (ho : m4.OuterOrder) {T : ℝ} (hT : 0 < T) :
    gap (m4.X T) ≤ spanGap 4 (m4.X T) + log (13/9) := by
  have hp : 0 < log (13/9) := log_pos (by norm_num)
  have h := m4.gap_bound 1 (log (13/9)) hp.le (by
    intro t ht h
    rw [one_mul] at h
    have hr := m4.row t ht
    have hc := hr.acceleration (ho t ht) (m4.law t ht) le_rfl
      (show 1*spanGap 4 (m4.X t) ≤ gap (m4.X t) by linarith)
    have hf := force_exp_decay hr.span_pos
      (show spanGap 4 (m4.X t) ≤ gap (m4.X t) by linarith)
    have he : 13/9 < exp (gap (m4.X t) - spanGap 4 (m4.X t)) :=
      (log_lt_iff_lt_exp (by norm_num)).mp (by linarith)
    norm_num at hc
    linarith only [hc, hf, mul_lt_mul_of_pos_right he (force_pos hr.gap_pos),
      force_pos hr.gap_pos]) T hT
  linarith

theorem gapBounds (ho : m4.OuterOrder) {T : ℝ} (hT : 0 < T)
    (hs : spanGap 4 (m4.X T) ≤ gap (m4.X T)) :
    GapBounds (spanGap 4 (m4.X T)) (gap (m4.X T)) :=
  ⟨(m4.row T hT).span_pos, hs, m4.relative_bound ho hT, m4.additive_bound ho hT⟩

end Motion

end
end HeatKernel.FirstFoot
