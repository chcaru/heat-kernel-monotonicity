/-
A comparison principle on the inverse-time half line.
Its hypotheses allow derivative singularities at the initial endpoint.
-/
import FirstFoot.Hyperbolic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot

/-- A continuous sublinear function starting at a nonpositive value cannot
have strictly positive second derivative everywhere that it is positive. -/
theorem barrier {w v f : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) (h0 : w 0 ≤ 0)
    (hlim : Tendsto (fun t => w t/t) atTop (𝓝 0))
    (hv : ∀ t, 0 < t → HasDerivAt w (v t) t)
    (hf : ∀ t, 0 < t → HasDerivAt v (f t) t)
    (hp : ∀ t, 0 < t → 0 < w t → 0 < f t) :
    ∀ t, 0 < t → w t ≤ 0 := by
  intro t ht
  by_contra! h
  let e := w t / (2*t)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨R, htR, hR⟩ := ((eventually_gt_atTop t).and
    (hlim.eventually (eventually_lt_nhds he))).exists
  have hR0 : 0 < R := ht.trans htR
  have hR' : w R < e * R := (div_lt_iff₀ hR0).mp hR
  let g := fun s => w s - e*s
  have hgt : 0 < g t := by dsimp [g,e]; field_simp; linarith
  have hgc : ContinuousOn g (Icc 0 R) :=
    (hw.mono Icc_subset_Ici_self).sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR0.le) hgc
  have hgx : 0 < g x := hgt.trans_le (hmax (show t ∈ Icc 0 R from ⟨ht.le, htR.le⟩))
  have hx0 : 0 < x := by
    refine lt_of_le_of_ne hx.1 ?_
    intro heq
    rw [← heq] at hgx
    simp [g] at hgx
    linarith
  have hxR : x < R := by
    refine lt_of_le_of_ne hx.2 ?_
    intro heq
    rw [heq] at hgx
    dsimp [g] at hgx
    linarith
  have hwx : 0 < w x := by dsimp [g] at hgx; nlinarith
  have hnear : Ioo 0 R ∩ w ⁻¹' Ioi 0 ∈ 𝓝 x :=
    inter_mem (Ioo_mem_nhds hx0 hxR) ((hv x hx0).continuousAt (Ioi_mem_nhds hwx))
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨a, hla, hax⟩ := exists_between hl
  obtain ⟨b, hxb, hbr⟩ := exists_between hr
  have hint := (Icc_subset_Ioo hla hbr).trans hs
  have ha := (hint (left_mem_Icc.mpr (hax.trans hxb).le)).1
  have hb := (hint (right_mem_Icc.mpr (hax.trans hxb).le)).1
  have hga := hmax (show a ∈ Icc 0 R from ⟨ha.1.le, ha.2.le⟩)
  have hgb := hmax (show b ∈ Icc 0 R from ⟨hb.1.le, hb.2.le⟩)
  change w a-e*a ≤ w x-e*x at hga
  change w b-e*b ≤ w x-e*x at hgb
  obtain ⟨p, hp', hvp⟩ := exists_hasDerivAt_eq_slope w v hax
    (hw.mono fun _ h' => ha.1.le.trans h'.1) (fun z hz => hv z (ha.1.trans hz.1))
  obtain ⟨q, hq', hvq⟩ := exists_hasDerivAt_eq_slope w v hxb
    (hw.mono fun _ h' => hx0.le.trans h'.1) (fun z hz => hv z (hx0.trans hz.1))
  have hvp' : e ≤ v p := by
    rw [hvp, le_div_iff₀ (sub_pos.mpr hax)]
    linarith
  have hvq' : v q ≤ e := by
    rw [hvq, div_le_iff₀ (sub_pos.mpr hxb)]
    linarith
  have hpq := hp'.2.trans hq'.1
  have hp0 := ha.1.trans hp'.1
  obtain ⟨z, hz, hfz⟩ := exists_hasDerivAt_eq_slope v f hpq
    (fun y hy => (hf y (hp0.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hf y (hp0.trans hy.1))
  have hpos := hp z (hp0.trans hz.1) (hint ⟨(hp'.1.trans hz.1).le, (hz.2.trans hq'.2).le⟩).2
  rw [hfz] at hpos
  exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hvq'.trans hvp')) (sub_nonneg.mpr hpq.le))) hpos

/-- Freezing the force bound at the final time avoids an initial value for k.
This is the velocity estimate used in Lemma 8.1. -/
theorem velocity_square {w u w' u' : ℝ → ℝ} {T k : ℝ}
    (hT : 0 < T) (hk : 0 ≤ k)
    (hw : ContinuousOn w (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (hw0 : w 0 = 0) (hu0 : u 0 = 0)
    (hdw : ∀ t ∈ Ioo 0 T, HasDerivAt w (w' t) t)
    (hdu : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hwpos : ∀ t ∈ Ioo 0 T, 0 ≤ w t) (hupos : ∀ t ∈ Ioo 0 T, 0 ≤ u t)
    (hww : ∀ t ∈ Ioo 0 T, w' t ≤ 3*u t)
    (huu : ∀ t ∈ Ioo 0 T, k*w t ≤ u' t) :
    k * w T ^ 2 ≤ 3 * u T ^ 2 := by
  let F := fun t => 3 * u t ^ 2 - k * w t ^ 2
  let D := fun t => 6*u t*u' t - 2*k*w t*w' t
  have hd (t) (ht : t ∈ Ioo 0 T) : HasDerivAt F (D t) t := by
    have h := (((hdu t ht).pow 2).const_mul 3).sub (((hdw t ht).pow 2).const_mul k)
    apply h.congr_deriv
    dsimp [D]
    ring
  have hF : MonotoneOn F (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
      ((continuousOn_const.mul (hu.pow 2)).sub (continuousOn_const.mul (hw.pow 2))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      dsimp [D]
      linarith only [mul_le_mul_of_nonneg_left (huu t ht) (hupos t ht),
        mul_le_mul_of_nonneg_left (hww t ht) (mul_nonneg hk (hwpos t ht))]
  have h := hF (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  simpa [F, hu0, hw0, sub_nonneg] using h

end HeatKernel.FirstFoot
