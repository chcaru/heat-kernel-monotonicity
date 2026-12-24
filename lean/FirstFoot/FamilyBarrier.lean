/-
A maximum principle for a finite family on an unbounded half line.
Only the acceleration of a currently largest violation matters.
-/
import FirstFoot.Barrier
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Filter.Finite
open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot

theorem acceleration_at_max {w v : ℝ → ℝ} {a x R : ℝ}
    (hx : 0 < x) (hR : x < R) (hm : IsMaxOn w (Icc 0 R) x)
    (hd : ∀ t, 0 < t → HasDerivAt w (v t) t)
    (ha : HasDerivAt v a x) : a ≤ 0 := by
  by_contra! hp
  have hz : v x = 0 := (hm.isLocalMax (Icc_mem_nhds hx hR)).hasDerivAt_eq_zero (hd x hx)
  have hnear : ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l⁻¹ • (v (x+l)-v x) :=
    ha.tendsto_slope_zero_right.eventually (eventually_gt_nhds hp)
  obtain ⟨d, hd0, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  obtain ⟨b, hxb, hb⟩ := exists_between (lt_min hR (show x < x+d from
    lt_add_of_pos_right x hd0))
  obtain ⟨z, hz', he⟩ := exists_hasDerivAt_eq_slope w v hxb
    (fun y hy => (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hx.trans hy.1))
  have hl := sub_pos.mpr hz'.1
  have hv : 0 < (z-x)⁻¹ • (v (x+(z-x))-v x) :=
    hpos (show z-x ∈ Ioo 0 d from ⟨hl, by linarith [(lt_min_iff.mp hb).2, hz'.2]⟩)
  rw [add_sub_cancel, hz, sub_zero, smul_eq_mul, he] at hv
  have hw := hm (show b ∈ Icc 0 R from ⟨(hx.trans hxb).le, (lt_min_iff.mp hb).1.le⟩)
  exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hl.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (sub_nonneg.mpr hxb.le)))

/-- Endpoint data are one-sided bounds on the growth of each component.
The conclusion also holds if the maximum is attained by several indices. -/
theorem family_barrier {ι : Type*} (I : Finset ι) (w v f : ι → ℝ → ℝ)
    (hw : ∀ i ∈ I, ContinuousOn (w i) (Ici 0))
    (h0 : ∀ i ∈ I, w i 0 ≤ 0)
    (hlim : ∀ i ∈ I, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, w i t/t < ε)
    (hv : ∀ i ∈ I, ∀ t, 0 < t → HasDerivAt (w i) (v i t) t)
    (hf : ∀ i ∈ I, ∀ t, 0 < t → HasDerivAt (v i) (f i t) t)
    (hp : ∀ i ∈ I, ∀ t, 0 < t → 0 < w i t → (∀ j ∈ I, w j t ≤ w i t) → 0 ≤ f i t) :
    ∀ i ∈ I, ∀ t, 0 < t → w i t ≤ 0 := by
  intro i hi t ht
  by_contra! ht'
  let ε := w i t / (3*t)
  have he : 0 < ε := by dsimp [ε]; positivity
  have ha : ∀ᶠ r in atTop, ∀ j ∈ I, w j r/r < ε :=
    I.eventually_all.mpr fun j hj => hlim j hj ε he
  obtain ⟨R, htR, hR⟩ := ((eventually_gt_atTop t).and ha).exists
  have hr := ht.trans htR
  let c := ε/R
  have hc : 0 < c := div_pos he hr
  have hcR : c*R = ε := div_mul_cancel₀ _ hr.ne'
  let g := fun j x => w j x - 2*ε*x + c*x^2
  let u := fun j x => v j x - 2*ε + 2*c*x
  have hgt : 0 < g i t := by
    have hε : ε*(3*t) = w i t := div_mul_cancel₀ _ (by positivity)
    unfold g
    linarith only [hε, ht', mul_pos hc (sq_pos_of_pos ht)]
  have hgc (j) (hj : j ∈ I) : ContinuousOn (g j) (Icc 0 R) :=
    (((hw j hj).mono Icc_subset_Ici_self).sub
      (continuous_const.mul continuous_id).continuousOn).add
        (continuous_const.mul (continuous_id.pow 2)).continuousOn
  have hsel : ∀ j ∈ I, ∃ y ∈ Icc 0 R, IsMaxOn (g j) (Icc 0 R) y :=
    fun j hj => isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le) (hgc j hj)
  choose! r hmem hmax using hsel
  obtain ⟨k, hk, hm⟩ := I.exists_max_image (fun j => g j (r j)) ⟨i,hi⟩
  have hgk : 0 < g k (r k) := hgt.trans_le
    ((hmax i hi (show t ∈ Icc 0 R from ⟨ht.le,htR.le⟩)).trans (hm i hi))
  have hx : 0 < r k := by
    refine lt_of_le_of_ne (hmem k hk).1 ?_
    intro eq
    rw [← eq] at hgk
    simp [g] at hgk
    exact hgk.not_ge (h0 k hk)
  have hxR : r k < R := by
    refine lt_of_le_of_ne (hmem k hk).2 ?_
    intro eq
    have := (div_lt_iff₀ hr).mp (hR k hk)
    rw [eq] at hgk
    unfold g at hgk
    linarith only [hgk, this, congrArg (fun x => x*R) hcR]
  have hwk : 0 < w k (r k) := by
    have hcp : c*(r k) ≤ ε := (mul_le_mul_of_nonneg_left hxR.le hc.le).trans hcR.le
    unfold g at hgk
    linarith only [hgk, mul_le_mul_of_nonneg_right hcp hx.le, mul_pos he hx]
  have hfk := hp k hk (r k) hx hwk (by
    intro j hj
    have h : g j (r k) ≤ g k (r k) := (hmax j hj (hmem k hk)).trans (hm j hj)
    unfold g at h
    linarith)
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt (g k) (u k z) z := by
    apply (((hv k hk z hz).fun_sub ((hasDerivAt_id' z).const_mul (2*ε))).fun_add
      ((hasDerivAt_pow 2 z).const_mul c)).congr_deriv
    unfold u
    norm_num
    ring
  have hdu : HasDerivAt (u k) (f k (r k) + 2*c) (r k) := by
    apply (((hf k hk (r k) hx).sub_const (2*ε)).fun_add
      ((hasDerivAt_id' (r k)).const_mul (2*c))).congr_deriv
    ring
  exact (add_pos_of_nonneg_of_pos hfk (by positivity : 0 < 2*c)).not_ge
    (acceleration_at_max hx hxR (hmax k hk) hd hdu)

end HeatKernel.FirstFoot
