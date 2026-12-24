/-
The value at the cut increases strictly with the angle. One regular point on top fixes its sign.
-/
import FirstFoot.ContourMinimum

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

theorem rise_all {f : ℝ → ℝ} (hc : ∀ t ∈ Heights, ContinuousAt f t)
    (hi : ∀ t ∈ Heights, ∀ᶠ s in 𝓝 t, t < s → f t < f s) :
    StrictMonoOn f Heights := by
  intro x hx y hy hxy
  have hin : Icc x y ⊆ Heights := fun _ hu => ⟨hx.1.trans_le hu.1,hu.2.trans_lt hy.2⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le)
    (show ContinuousOn f (Icc x y) from fun s hs => (hc _ (hin hs)).continuousWithinAt)
  have he : t = y := by
    by_contra h
    have h' := lt_of_le_of_ne ht.2 h
    have hp : ∀ᶠ s in 𝓝[>] t, (t < s → f t < f s) ∧ s < y ∧ t < s :=
      ((hi _ (hin ht)).filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds h').filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨s,hg,hb,ha⟩ := hp.exists
    exact (hg ha).not_ge (hm ⟨ht.1.trans ha.le,hb.le⟩)
  subst t
  have hp : ∀ᶠ s in 𝓝[>] x, (x < s → f x < f s) ∧ s < y ∧ x < s :=
    ((hi _ hx).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds hxy).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨s,hg,hb,ha⟩ := hp.exists
  exact (hg ha).trans_le (hm ⟨ha.le,hb.le⟩)

structure AlongTop (F : ℂ → ℂ) (a : ℝ → ℝ → ℝ) (y : ℝ) : Prop where
  sign : 0 < (F (pt y π)).re
  lift : Tendsto (a y) (𝓝[<] π) (𝓝 0)

def Cuts (a : ℝ → ℝ → ℝ) (x : ℝ → ℝ) := ∀ t ∈ Heights, Cut (fun u => a u t) (x t)

theorem height_cont {J F : ℂ → ℂ} (hd : ∀ z, HasDerivAt J (F z) z)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContinuousAt x t) :
    ContinuousAt (fun s => height J (x s) s) t := by
  have hc : ContinuousAt (fun s => pt (x s) s) t :=
    hx.ofReal.add (continuousAt_id.ofReal.mul_const _)
  exact Complex.continuous_im.continuousAt.comp ((hd _).continuousAt.comp (f := fun s => pt (x s) s) hc)

namespace Rays

variable {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} (h : Rays F a) (hd : ∀ z, HasDerivAt J (F z) z)
  {x : ℝ → ℝ} (hx : Cuts a x)

include h hd hx

theorem increasing : StrictMonoOn (fun s => height J (x s) s) Heights := by
  refine rise_all (fun t ht => height_cont hd (h.stable ht hx)) fun t ht => ?_
  have hc := h.stable ht hx
  have h0 : a (x t) t = 0 := (hx t ht).zero
  obtain ⟨r,hr,he,_⟩ := h.phase (x t) t ht
  have hp : 0 < (F (pt (x t) t)).re := by rw [he,h0,cos_zero,mul_one]; exact hr
  have hf : ContinuousAt (fun s => a (x s) t) t := (h.across ht).continuousAt.comp hc
  have hl : |a (x t) t| < t := by rw [h0,abs_zero]; exact ht.1
  filter_upwards [hf.abs.tendsto.eventually (eventually_lt_nhds hl),
    vertical_change hd hc hp] with s hs hv
  intro hst
  exact (h.minimum ht hd (hx t ht) hs).trans_lt (hv.1 hst)

theorem negative {y : ℝ} (hy : AlongTop F a y) (hz : height J y π = 0)
    {t : ℝ} (ht : t ∈ Heights) : height J (x t) t < 0 := by
  have he : ∀ᶠ s in 𝓝[<] π, |a y s| < s := by
    apply (hy.lift.abs.eventually_lt (tendsto_id.mono_left nhdsWithin_le_nhds))
    simpa using pi_pos
  have hv := vertical_change (w := fun _ => y) hd continuousAt_const hy.sign
  obtain ⟨s,hs,hv',hl,hr⟩ := (he.and ((hv.filter_mono nhdsWithin_le_nhds).and
    (((eventually_gt_nhds ht.2).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ s in 𝓝[<] π, s < π from self_mem_nhdsWithin)))).exists
  have hi : s ∈ Heights := ⟨ht.1.trans hl,hr⟩
  exact (h.increasing hd hx ht hi hl).trans
    ((h.minimum hi hd (hx s hi) hs).trans_lt ((hv'.2 hr).trans_eq hz))

end Rays

end Contour

end
end HeatKernel.FirstFoot
