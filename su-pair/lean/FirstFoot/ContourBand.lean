/-
Existence and uniqueness of the real level in the central band.
-/
import FirstFoot.ContourIncrease

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

def turn (a : ℝ → ℝ → ℝ) (x t : ℝ) := a x t - π

structure Band (J F : ℂ → ℂ) (a : ℝ → ℝ → ℝ) : Prop where
  deriv : ∀ z, HasDerivAt J (F z) z
  zero : ∀ y, height J y π = 0
  left : Rays F a
  right : Rays (-F) (turn a)
  pinL : ∃ y, AlongTop F a y
  pinR : ∃ y, AlongTop (-F) (turn a) y

structure InBand (J : ℂ → ℂ) (a : ℝ → ℝ → ℝ) (t x : ℝ) : Prop where
  lower : 0 < a x t
  upper : a x t < π
  real : height J x t = 0

namespace Band

variable {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} (H : Band J F a) {t x y : ℝ}
include H

theorem up (ht : t ∈ Heights) (hx : 0 < a x t) (hx' : a x t < π) :
    0 < (F (pt x t)).im := by
  obtain ⟨r,hr,_,hi⟩ := H.left.phase x t ht
  rw [hi]
  exact mul_pos hr (sin_pos_of_pos_of_lt_pi hx hx')

theorem increase (ht : t ∈ Heights) (hxy : x < y) (hx : 0 < a x t) (hy : a y t < π) :
    height J x t < height J y t := by
  obtain ⟨l,hl⟩ := H.left.cut ht (diff_field H.deriv)
  obtain ⟨r,hr⟩ := H.right.cut ht (diff_field H.deriv).neg
  have hder (u : ℝ) : HasDerivAt (fun v => height J v t) (F (pt u t)).im u :=
    hor (H.deriv _)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (fun w _ => (hder w).continuousAt.continuousWithinAt) (fun w _ => hder w)
  have hr' : turn a y t < 0 := sub_neg.mpr hy
  have hu' : turn a u t < 0 := hr.left _ (hu.2.trans (hr.neg hr'))
  have hp := H.up ht (hl.right u ((hl.pos hx).trans hu.1)) (sub_neg.mp hu')
  exact sub_pos.mp ((mul_pos hp (sub_pos.mpr hxy)).trans_eq
    ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he))

theorem above (ht : t ∈ Heights) (hx : InBand J a t x)
    (hy : a y t < π) (hz : height J y t < 0) : y < x := by
  rcases lt_trichotomy y x with he|he|he
  · exact he
  · subst y
    exact (hz.ne hx.real).elim
  exact ((H.increase ht he hx.lower hy).not_ge (hz.le.trans_eq hx.real.symm)).elim

theorem below (ht : t ∈ Heights) (hx : InBand J a t x)
    (hy : 0 < a y t) (hz : 0 < height J y t) : x < y := by
  rcases lt_trichotomy x y with he|he|he
  · exact he
  · subst y
    exact (hz.ne' hx.real).elim
  exact ((H.increase ht he hy hx.upper).not_ge (hx.real.trans_le hz.le)).elim

theorem unique (ht : t ∈ Heights) (hx : InBand J a t x) (hy : InBand J a t y) : x = y := by
  rcases lt_trichotomy x y with he|he|he
  · exact ((H.increase ht he hx.lower hy.upper).ne (hx.real.trans hy.real.symm)).elim
  · exact he
  exact ((H.increase ht he hy.lower hx.upper).ne (hy.real.trans hx.real.symm)).elim

theorem find_point (ht : t ∈ Heights) : ∃ x, InBand J a t x := by
  choose! l hl using fun s (hs : s ∈ Heights) => H.left.cut hs (diff_field H.deriv)
  choose! r hr using fun s (hs : s ∈ Heights) => H.right.cut hs (diff_field H.deriv).neg
  obtain ⟨y,hy⟩ := H.pinL
  obtain ⟨z,hz⟩ := H.pinR
  have hlo := H.left.negative H.deriv hl hy (H.zero _) ht
  have hd : ∀ w, HasDerivAt (-J) ((-F) w) w := fun w => (H.deriv w).neg
  have he : height (-J) = fun v s => -height J v s := by
    funext v s
    simp [height]
  have hhi := H.right.negative hd hr hz (by rw [he]; simp [H.zero]) ht
  rw [he,neg_lt_zero] at hhi
  have hr' : a (r t) t = π := sub_eq_zero.mp (hr _ ht).zero
  have hlt := (hl t ht).pos (x := r t) (by rw [hr']; exact pi_pos)
  have hc : Continuous (fun u => height J u t) := by
    exact continuous_iff_continuousAt.mpr fun u => (hor (H.deriv (pt u t))).continuousAt
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hlt.le hc.continuousOn
    (show 0 ∈ Icc (height J (l t) t) (height J (r t) t) from ⟨hlo.le,hhi.le⟩)
  change height J w t = 0 at hw'
  have hs := lt_of_le_of_ne hw.1 (fun e => hlo.ne (e.symm ▸ hw'))
  have hf := lt_of_le_of_ne hw.2 (fun e => hhi.ne' (e ▸ hw'))
  exact ⟨w,(hl t ht).right w hs,sub_neg.mp ((hr t ht).left _ hf),hw'⟩

end Band

end Contour

end
end HeatKernel.FirstFoot
