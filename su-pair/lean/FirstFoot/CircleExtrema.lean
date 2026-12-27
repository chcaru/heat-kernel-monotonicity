/-
Propagating two ordered extrema through a differential recurrence.
The argument uses reflection at the two endpoints of a compact interval.
-/
import FirstFoot.FamilyBarrier
import Mathlib.Topology.Order.IntermediateValue

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {f v : ℝ → ℝ} {s t a b T x : ℝ}

private theorem max_accel (hx : a < x) (hb : x < b) (hm : IsMaxOn f (Icc a b) x)
    (hd : ∀ y, HasDerivAt f (v y) y) {u : ℝ} (ha : HasDerivAt v u x) : u ≤ 0 := by
  by_contra! hp
  have hz : v x = 0 := (hm.isLocalMax (Icc_mem_nhds hx hb)).hasDerivAt_eq_zero (hd x)
  have hnear : ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l⁻¹ • (v (x+l)-v x) :=
    ha.tendsto_slope_zero_right.eventually (eventually_gt_nhds hp)
  obtain ⟨d, hd0, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hb (show x < x+d from
    lt_add_of_pos_right x hd0))
  obtain ⟨z, hz', he⟩ := exists_hasDerivAt_eq_slope f v hxy
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => hd z)
  have hl := sub_pos.mpr hz'.1
  have hv : 0 < (z-x)⁻¹ • (v (x+(z-x))-v x) :=
    hpos (show z-x ∈ Ioo 0 d from ⟨hl, by linarith [(lt_min_iff.mp hy).2, hz'.2]⟩)
  rw [add_sub_cancel, hz, sub_zero, smul_eq_mul, he] at hv
  have hw := hm (show y ∈ Icc a b from ⟨(hx.trans hxy).le, (lt_min_iff.mp hy).1.le⟩)
  exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hl.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (sub_nonneg.mpr hxy.le)))

/-- On opposite sides of a zero, move to a positive maximum and a
negative minimum. Both extrema obey the ordinary second derivative
test, even at the endpoints of the half period. -/
theorem extrema {w : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (v y) y)
    (ha : ∀ y, HasDerivAt v (w y) y)
    (he : ∀ y, f (-y) = f y) (hr : ∀ y, f (2*T-y) = f y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hp : 0 < f s) (hn : f t < 0) :
    ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ T ∧ f s ≤ f x ∧ f y ≤ f t ∧ w x ≤ 0 ∧ 0 ≤ w y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  obtain ⟨r,hy,heq⟩ := intermediate_value_Icc' hst.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (f t) (f s) from ⟨hn.le,hp.le⟩)
  have h0 := hs.trans hy.1
  have h1 := hy.2.trans ht
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h0) hc.continuousOn
  obtain ⟨y,hy',hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h1) hc.continuousOn
  have hx1 := hm (show s ∈ Icc 0 r from ⟨hs,hy.1⟩)
  have hy1 := hl (show t ∈ Icc r T from ⟨hy.2,ht⟩)
  have hx2 : x < r := lt_of_le_of_ne hx.2 (by
    intro h
    rw [h,heq] at hx1
    exact hp.not_ge hx1)
  have hy2 : r < y := lt_of_le_of_ne hy'.1 (by
    intro h
    rw [← h,heq] at hy1
    exact hn.not_ge hy1)
  refine ⟨x,y,hx.1,hx2.trans hy2,hy'.2,hx1,hy1,?_,?_⟩
  · have hbig : IsMaxOn f (Icc (-r) r) x := by
      intro u hu
      change f u ≤ f x
      rcases le_total 0 u with h | h
      · exact hm (show u ∈ Icc 0 r from ⟨h,hu.2⟩)
      rw [← he u]
      exact hm (show -u ∈ Icc 0 r from ⟨by linarith, by linarith [hu.1]⟩)
    exact max_accel (by linarith [hx.1]) hx2 hbig hd (ha x)
  · have hbig : IsMaxOn (fun z => -f z) (Icc r (2*T-r)) y := by
      intro u hu
      change -f u ≤ -f y
      apply neg_le_neg
      rcases le_total u T with h | h
      · exact hl (show u ∈ Icc r T from ⟨hu.1,h⟩)
      rw [← hr u]
      exact hl (show 2*T-u ∈ Icc r T from ⟨by linarith [hu.2], by linarith⟩)
    have h := max_accel hy2 (by linarith [hy'.2]) hbig
      (v := fun z => -v z) (fun z => (hd z).neg) (ha y).neg
    exact neg_nonpos.mp h

end
end HeatKernel.FirstFoot.Circle
