/-
A first-derivative comparison for a finite family on a closed interval.
Only a currently largest component needs a derivative bound.
-/
import FirstFoot.FamilyBarrier

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


theorem speed_at_max {u : ℝ → ℝ} {x v R : ℝ} (hx : 0 < x) (hR : x ≤ R)
    (hm : IsMaxOn u (Icc 0 R) x) (hd : HasDerivAt u v x) : 0 ≤ v := by
  by_contra! hneg
  have h : ∀ᶠ l in 𝓝[<] (0:ℝ), l⁻¹ • (u (x+l)-u x) < 0 :=
    hd.tendsto_slope_zero_left.eventually (eventually_lt_nhds hneg)
  obtain ⟨a,ha,h'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  obtain ⟨t,ht0,ht⟩ := exists_between (max_lt ha (neg_neg_of_pos hx))
  have hm' := hm (show x+t ∈ Icc 0 R from ⟨by linarith only [(max_lt_iff.mp ht0).2],by linarith⟩)
  have hv : t⁻¹ • (u (x+t)-u x) < 0 := h' ⟨(max_lt_iff.mp ht0).1,ht⟩
  rw [smul_eq_mul] at hv
  exact hv.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le) (sub_nonpos.mpr hm'))

theorem speed_barrier {ι : Type*} (I : Finset ι) (w v : ι → ℝ → ℝ)
    (hw : ∀ i ∈ I, ContinuousOn (w i) (Ici 0))
    (hz : ∀ i ∈ I, w i 0 ≤ 0)
    (hd : ∀ i ∈ I, ∀ t, 0 < t → HasDerivAt (w i) (v i t) t)
    (hm : ∀ i ∈ I, ∀ t, 0 < t → 0 < w i t → (∀ j ∈ I, w j t ≤ w i t) → v i t < 0)
    {T : ℝ} (ht : 0 < T) (i : ι) (hi : i ∈ I) : w i T ≤ 0 := by
  have hsel : ∀ j ∈ I, ∃ y ∈ Icc 0 T, IsMaxOn (w j) (Icc 0 T) y :=
    fun j hj => isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
      ((hw j hj).mono Icc_subset_Ici_self)
  choose! r hmem hmax using hsel
  obtain ⟨k,hk,h⟩ := I.exists_max_image (fun j => w j (r j)) ⟨i,hi⟩
  by_contra! hp
  have hpos := hp.trans_le ((hmax i hi (right_mem_Icc.mpr ht.le)).trans (h i hi))
  have hx : 0 < r k := by
    refine lt_of_le_of_ne (hmem k hk).1 ?_
    intro he
    rw [← he] at hpos
    exact hpos.not_ge (hz k hk)
  exact (hm k hk _ hx hpos (fun j hj => (hmax j hj (hmem k hk)).trans (h j hj))).not_ge
    (speed_at_max hx (hmem k hk).2 (hmax k hk) (hd k hk _ hx))

end
end HeatKernel.FirstFoot
