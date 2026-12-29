/-
The shortest-vector triangle with no empty-sphere assumption.
The in-subgroup and out-of-subgroup comparisons use different
lower bounds on each difference.
-/
import PolarHeat.Nearest

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma weights {u L c : ℝ} (hu : 0 < u) (hL : u ≤ L) (hc : 0 < c)
    (hcu : 2 * c ≤ u) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 / 2 ∧
      2 * (a * u + b * c) = u ∧ 2 * (a * c + b * L) = L := by
  have huc : c < u := by linarith
  have hcL : c < L := huc.trans_le hL
  have hp : 0 < L := hc.trans hcL
  have hd : 0 < u * L - c ^ 2 := by nlinarith [mul_lt_mul_of_pos_left hcL hu, mul_lt_mul_of_pos_right huc hc]
  have hd' : 0 < 2 * (u * L - c ^ 2) := by positivity
  refine ⟨L * (u - c) / (2 * (u * L - c ^ 2)), u * (L - c) / (2 * (u * L - c ^ 2)),
    div_pos (mul_pos hp (sub_pos.mpr huc)) hd', ?_, ?_, ?_, ?_⟩
  · exact (div_le_div_iff_of_pos_right hd').mpr (by nlinarith)
  · rw [div_lt_div_iff₀ hd' (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc, div_eq_iff hd'.ne']
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc, div_eq_iff hd'.ne']
    ring

private lemma two_scales {u L c a b t x y : ℝ}
    (hu : 0 < u) (hc : 0 < c)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2)
    (hb' : 2 * (a * c + b * L) = L)
    (ht : L ≤ t) (hx : 2 * x ≤ u + t - L) (hy : 2 * y ≤ L + t - u) :
    2 * (a * x + b * y) < t := by
  have hs : a + b < 1 := by linarith
  have hi : (a + b - 1) * L + (b - a) * (L - u) < 0 := by
    nlinarith [mul_pos ha hc, mul_le_mul_of_nonneg_right hab hu.le]
  linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs.le),
    mul_le_mul_of_nonneg_left hx ha.le, mul_le_mul_of_nonneg_left hy (ha.le.trans hab)]

variable {L : Submodule ℤ V} {v w : V}

/-- The hypotheses on z are the ordinary short-shell inequalities or
the two different bounds that follow from a shortest representative
outside the proposed splitting subgroup. -/
theorem exists_triple (hv : v ∈ L) (hw : w ∈ L) (hv0 : v ≠ 0)
    (hlen : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2) (hc : 0 < ⟪v, w⟫) (hcv : 2 * ⟪v, w⟫ ≤ ‖v‖ ^ 2)
    (ht : ∀ z ∈ L, z ≠ 0 → z ≠ v → z ≠ w →
      (‖v‖ ^ 2 ≤ ‖v - z‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ ‖w - z‖ ^ 2) ∨
      (‖w‖ ^ 2 ≤ ‖z‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ ‖v - z‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ ‖w - z‖ ^ 2)) :
    ∃ q, Triple L q v w := by
  have hp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv0) _
  have hw0 : w ≠ 0 := by intro e; simp [e] at hc
  have hvw : v ≠ w := by
    intro e
    rw [← e, real_inner_self_eq_norm_sq] at hcv
    linarith
  obtain ⟨a, b, ha, hab, hb, ha', hb'⟩ := weights hp hlen hc hcv
  have hs : a + b < 1 := by linarith
  let q := a • v + b • w
  have eq (z : V) : ⟪q, z⟫ = a * ⟪v, z⟫ + b * ⟪w, z⟫ := by
    simp only [q, inner_add_left, real_inner_smul_left]
  have ev : 2 * ⟪q, v⟫ = ‖v‖ ^ 2 := by
    rw [eq, real_inner_self_eq_norm_sq, real_inner_comm v w]
    exact ha'
  have ew : 2 * ⟪q, w⟫ = ‖w‖ ^ 2 := by
    rw [eq, real_inner_self_eq_norm_sq]
    exact hb'
  have gap (z : V) (hz : z ∈ L) (h0 : z ≠ 0) (h1 : z ≠ v) (h2 : z ≠ w) :
      2 * ⟪q, z⟫ < ‖z‖ ^ 2 := by
    rw [eq]
    rcases ht z hz h0 h1 h2 with ⟨h, h'⟩ | ⟨h, hv', hw'⟩
    · have hm := mul_lt_mul_of_pos_right hs (pow_pos (norm_pos_iff.mpr h0) 2)
      linarith [mul_le_mul_of_nonneg_left (min_inner_bound h) ha.le,
        mul_le_mul_of_nonneg_left (min_inner_bound h') (ha.le.trans hab)]
    · exact two_scales hp hc ha hab hb hb' h
        (inner_bound_of_sub hv') (inner_bound_of_sub hw')
  have hq : InCell L q := by
    rw [cell_iff]
    intro z hz
    by_cases h0 : z = 0
    · simp [h0]
    by_cases h1 : z = v
    · exact h1.symm ▸ ev.le
    by_cases h2 : z = w
    · exact h2.symm ▸ ew.le
    exact (gap z hz h0 h1 h2).le
  refine ⟨q, hv0, hw0, hvw, ?_, a, b, ha, ha.trans_le hab, hs, rfl⟩
  intro z
  constructor
  · intro h
    by_contra! hne
    exact (gap z h.1 hne.1 hne.2.1 hne.2.2).ne ((hq.nearest_iff h.1).mp h)
  · rintro (rfl | rfl | rfl)
    · exact hq
    · exact (hq.nearest_iff hv).mpr ev
    · exact (hq.nearest_iff hw).mpr ew
end
end PolarHeat
