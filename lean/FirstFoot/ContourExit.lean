/-
The graph can cross a side only outwards. The top endpoint alone confines it.
-/
import FirstFoot.ContourAnchor

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

theorem stay_positive {f : ℝ → ℝ} (hc : ∀ t ∈ Heights, ContinuousAt f t)
    (he : ∀ᶠ s in 𝓝[<] π, 0 < f s)
    (hd : ∀ t ∈ Heights, f t = 0 → ∃ v < (0:ℝ), HasDerivAt f v t)
    {t : ℝ} (ht : t ∈ Heights) : 0 < f t := by
  by_contra! h
  obtain ⟨u,hu,hl,hr⟩ := (he.and (((eventually_gt_nhds ht.2).filter_mono
    nhdsWithin_le_nhds).and (show ∀ᶠ s in 𝓝[<] π, s < π from self_mem_nhdsWithin))).exists
  have hin : Icc t u ⊆ Heights := fun _ hv => ⟨ht.1.trans_le hv.1,hv.2.trans_lt hr⟩
  have hcc : ContinuousOn f (Icc t u) := fun s hs => (hc _ (hin hs)).continuousWithinAt
  have hm : IsCompact (Icc t u ∩ f ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset
    (hcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨w,hw,hw'⟩ := hm.exists_isMaxOn
    (show (Icc t u ∩ f ⁻¹' Iic 0).Nonempty from ⟨t,⟨le_rfl,hl.le⟩,h⟩) continuousOn_id
  have hw0 : f w ≤ 0 := hw.2
  have hw1 : w < u := lt_of_le_of_ne hw.1.2 (fun heq => hu.not_ge (heq ▸ hw0))
  have hw2 := hin hw.1
  have hh : ∀ᶠ s in 𝓝[>] w, f s < 0 := by
    rcases hw0.eq_or_lt with heq|hne
    · obtain ⟨v,hv,hv'⟩ := hd w hw2 heq
      have hp : 𝓝[>] w ≤ 𝓝[≠] w := nhdsWithin_mono _ (fun _ hy => (show w < _ from hy).ne')
      filter_upwards [(hv'.tendsto_slope.eventually (eventually_lt_nhds hv)).filter_mono hp,
        (show ∀ᶠ s in 𝓝[>] w, w < s from self_mem_nhdsWithin)] with s hs hw'
      rw [slope_def_field,heq,sub_zero] at hs
      exact lt_of_not_ge fun hn => hs.not_ge (div_nonneg hn (sub_pos.mpr hw').le)
    exact ((hc w hw2).eventually (eventually_lt_nhds hne)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,h1,h2⟩ := (hh.and (((eventually_lt_nhds hw1).filter_mono
    nhdsWithin_le_nhds).and (show ∀ᶠ s in 𝓝[>] w, w < s from self_mem_nhdsWithin))).exists
  exact h2.not_ge (hw' (show s ∈ Icc t u ∩ f ⁻¹' Iic 0 from
    ⟨⟨hw.1.1.trans h2.le,h1.le⟩,hs.le⟩))

structure Sides (F : ℂ → ℂ) (a : ℝ → ℝ → ℝ) (l r : ℝ) : Prop where
  left : ∀ t ∈ Heights, π/2 ≤ a l t → ∀ s ∈ Ioo 0 t, (F (pt l s)).re < 0
  right : ∀ t ∈ Heights, a r t ≤ π/2 → ∀ s ∈ Ioo 0 t, 0 < (F (pt r s)).re

theorem level_real {J F : ℂ → ℂ} (hd : ∀ z, HasDerivAt J (F z) z)
    {w t : ℝ} (ht : t ∈ Heights) (h₀ : height J w 0 = 0) (h₁ : height J w t = 0) :
    ∃ s ∈ Ioo 0 t, (F (pt w s)).re = 0 := by
  have he (s : ℝ) : HasDerivAt (height J w) (F (pt w s)).re s := vert (hd _)
  obtain ⟨s,hs,hv⟩ := exists_hasDerivAt_eq_slope _ _ ht.1
    (fun y _ => (he _).continuousAt.continuousWithinAt) (fun y _ => he y)
  exact ⟨s,hs,by simpa [h₀,h₁] using hv⟩

namespace Band

variable {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
  (H : Band J F a) (hx : Selected J a x)
include H hx

theorem derivative {t : ℝ} (ht : t ∈ Heights) :
    HasDerivAt x (-(F (pt (x t) t)).re/(F (pt (x t) t)).im) t :=
  implicit_deriv H.deriv (H.continuous hx ht)
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (hx s hs).real)
    (H.up ht (hx t ht).lower (hx t ht).upper).ne'

theorem confined {l r b : ℝ} (h0 : ∀ y, height J y 0 = 0)
    (hb : Anchor F a b) (hi : b ∈ Ioo l r) (hs : Sides F a l r)
    {t : ℝ} (ht : t ∈ Heights) : x t ∈ Ioo l r := by
  have he := H.top hx hb
  constructor
  · refine sub_pos.mp (stay_positive (f := fun s => x s-l)
      (fun _ hu => (H.continuous hx hu).sub continuousAt_const)
      ((he.sub_const l).eventually (eventually_gt_nhds (sub_pos.mpr hi.1))) ?_ ht)
    intro s hu hz
    have hl := sub_eq_zero.mp hz
    obtain ⟨w,hw,hw'⟩ := level_real H.deriv hu (h0 _) (hx s hu).real
    have ha : a (x s) s < π/2 := by
      by_contra! h
      rw [hl] at h hw'
      exact (hs.left s hu h w hw).ne hw'
    obtain ⟨v,hv,hre,_⟩ := H.left.phase (x s) s hu
    have hp := H.up hu (hx s hu).lower (hx s hu).upper
    have hq : 0 < (F (pt (x s) s)).re := by
      rw [hre]
      exact mul_pos hv (cos_pos_of_mem_Ioo ⟨by linarith [(hx s hu).lower,pi_pos],ha⟩)
    exact ⟨_,div_neg_of_neg_of_pos (neg_neg_of_pos hq) hp,(H.derivative hx hu).sub_const l⟩
  refine sub_pos.mp (stay_positive (f := fun s => r-x s)
    (fun _ hu => continuousAt_const.sub (H.continuous hx hu))
    ((he.const_sub r).eventually (eventually_gt_nhds (sub_pos.mpr hi.2))) ?_ ht)
  intro s hu hz
  have hl := (sub_eq_zero.mp hz).symm
  obtain ⟨w,hw,hw'⟩ := level_real H.deriv hu (h0 _) (hx s hu).real
  have ha : π/2 < a (x s) s := by
    by_contra! h
    rw [hl] at h hw'
    exact (hs.right s hu h w hw).ne' hw'
  obtain ⟨v,hv,hre,_⟩ := H.left.phase (x s) s hu
  have hp := H.up hu (hx s hu).lower (hx s hu).upper
  have hq : (F (pt (x s) s)).re < 0 := by
    rw [hre]
    exact mul_neg_of_pos_of_neg hv (cos_neg_of_pi_div_two_lt_of_lt ha
      (by linarith [(hx s hu).upper,pi_pos]))
  exact ⟨_,neg_neg_of_pos (div_pos (neg_pos.mpr hq) hp),(H.derivative hx hu).const_sub r⟩

end Band

end Contour

end
end HeatKernel.FirstFoot
