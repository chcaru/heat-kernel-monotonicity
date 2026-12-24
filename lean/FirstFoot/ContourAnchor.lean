/-
Continuity of the graph and its upper endpoint by comparison at fixed radii.
-/
import FirstFoot.ContourBand

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

def Selected (J : ℂ → ℂ) (a : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :=
  ∀ t ∈ Heights, InBand J a t (x t)

structure Anchor (F : ℂ → ℂ) (a : ℝ → ℝ → ℝ) (b : ℝ) : Prop where
  lower : ∀ y < b, ∃ w, y < w ∧ AlongTop F a w
  upper : ∀ y > b, ∃ w, w < y ∧ AlongTop (-F) (turn a) w

theorem near_top {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} {y : ℝ}
    (hd : ∀ z, HasDerivAt J (F z) z) (hz : height J y π = 0)
    (hy : AlongTop F a y) :
    ∀ᶠ s in 𝓝[<] π, s ∈ Heights ∧ |a y s| < π ∧ height J y s < 0 := by
  have he := vertical_change (w := fun _ => y) hd continuousAt_const hy.sign
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hy.lift.abs.eventually
    (eventually_lt_nhds (show |(0:ℝ)| < π by simpa using pi_pos)),(eventually_gt_nhds pi_pos).filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ s in 𝓝[<] π, s < π from self_mem_nhdsWithin)] with s hs hl hu hr
  exact ⟨⟨hu,hr⟩,hl,(hs.2 hr).trans_eq hz⟩

namespace Band

variable {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
  (H : Band J F a) (hx : Selected J a x)
include H hx

theorem continuous {t : ℝ} (ht : t ∈ Heights) : ContinuousAt x t := by
  have hl := (hx t ht).lower
  have hr := (hx t ht).upper
  have he := (hx t ht).real
  have hc (y : ℝ) : ContinuousAt (height J y) t := (vert (H.deriv _)).continuousAt
  have ha := H.left.across ht
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have h : ∀ᶠ y in 𝓝[<] (x t), b < y ∧ a y t ∈ Heights ∧ y < x t :=
      ((eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds).and
        ((ha.continuousWithinAt.eventually (isOpen_Ioo.eventually_mem ⟨hl,hr⟩)).and
        self_mem_nhdsWithin)
    obtain ⟨y,hy,hi,hu⟩ := h.exists
    have hv := (H.increase ht hu hi.1 hr).trans_eq he
    filter_upwards [isOpen_Ioo.mem_nhds ht,(hc y).eventually (eventually_lt_nhds hv),
      (H.left.up ht y).eventually (eventually_lt_nhds hi.2)] with s hs hv' ha'
    exact hy.trans (H.above hs (hx s hs) ha' hv')
  have h : ∀ᶠ y in 𝓝[>] (x t), y < b ∧ a y t ∈ Heights ∧ x t < y :=
    ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds).and
      ((ha.continuousWithinAt.eventually (isOpen_Ioo.eventually_mem ⟨hl,hr⟩)).and
      self_mem_nhdsWithin)
  obtain ⟨y,hy,hi,hu⟩ := h.exists
  have hv := he.symm.trans_lt (H.increase ht hu hl hi.2)
  filter_upwards [isOpen_Ioo.mem_nhds ht,(hc y).eventually (eventually_gt_nhds hv),
    (H.left.up ht y).eventually (eventually_gt_nhds hi.1)] with s hs hv' ha'
  exact (H.below hs (hx s hs) ha' hv').trans hy

theorem top {b : ℝ} (hb : Anchor F a b) : Tendsto x (𝓝[<] π) (𝓝 b) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨w,hw,he⟩ := hb.lower y hy
    filter_upwards [near_top H.deriv (H.zero _) he] with s hs
    exact hw.trans (H.above hs.1 (hx s hs.1) (abs_lt.mp hs.2.1).2 hs.2.2)
  obtain ⟨w,hw,he⟩ := hb.upper y hy
  have hd : ∀ z, HasDerivAt (-J) ((-F) z) z := fun z => (H.deriv z).neg
  have hh (s : ℝ) : height (-J) w s = -height J w s := by simp [height]
  filter_upwards [near_top hd (by rw [hh,H.zero,neg_zero]) he] with s hs
  obtain ⟨hs,hg,hv⟩ := hs
  rw [hh,neg_lt_zero] at hv
  exact (H.below hs (hx s hs) (by unfold turn at hg; linarith [(abs_lt.mp hg).1]) hv).trans hw

end Band

end Contour

end
end HeatKernel.FirstFoot
