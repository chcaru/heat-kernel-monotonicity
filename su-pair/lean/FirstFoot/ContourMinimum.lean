/-
Local minima on a horizontal line. A mean value compares heights on nearby lines.
-/
import FirstFoot.ContourRay

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

variable {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} {t x y : ℝ}

theorem diff_field (hd : ∀ z, HasDerivAt J (F z) z) : Differentiable ℂ F := by
  have hj : Differentiable ℂ J := fun z => (hd z).differentiableAt
  rw [show F = deriv J by funext z; exact (hd z).deriv.symm]
  exact hj.deriv

def height (J : ℂ → ℂ) (x t : ℝ) := (J (pt x t)).im

theorem Rays.minimum (h : Rays F a) (ht : t ∈ Heights)
    (hd : ∀ z, HasDerivAt J (F z) z) (hx : Cut (fun u => a u t) x)
    (hy : |a y t| < t) :
    height J x t ≤ height J y t := by
  obtain ⟨w,hw,he⟩ := intermediate (f := fun u => height J u t)
    (d := fun u => (F (pt u t)).im) (fun u => hor (hd _)) x y
  obtain ⟨r,hr,_,hi⟩ := h.phase w t ht
  rw [← sub_nonneg,he,hi]
  rcases mem_uIcc.mp hw with hw|hw
  · have hp : 0 ≤ a w t := by
      rcases hw.1.eq_or_lt with e|e
      · exact le_of_eq (e ▸ hx.zero.symm)
      exact (hx.right _ e).le
    have hu : a w t ≤ a y t := by
      rcases hw.2.eq_or_lt with e|e
      · rw [e]
      exact (h.direct t ht).left hy e
    exact mul_nonneg (mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi hp
      (hu.trans ((abs_lt.mp hy).2.trans ht.2).le))) (sub_nonneg.mpr (hw.1.trans hw.2))
  have hp : a w t ≤ 0 := by
    rcases hw.2.eq_or_lt with e|e
    · exact le_of_eq (e.symm ▸ hx.zero)
    exact (hx.left _ e).le
  have hu : a y t ≤ a w t := by
    rcases hw.1.eq_or_lt with e|e
    · rw [e]
    exact (h.direct t ht).right hy e
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le
    (sin_nonpos_of_nonpos_of_neg_pi_le hp (by linarith only [hu,(abs_lt.mp hy).1,ht.2])))
    (sub_nonpos.mpr (hw.1.trans hw.2))

theorem between_tendsto {u : ℝ → ℝ} (hu : ∀ s, u s ∈ [[t,s]]) : ContinuousAt u t ∧ u t = t := by
  have hm := (tendsto_const_nhds (x := t) (f := 𝓝 t)).min tendsto_id
  have hM := (tendsto_const_nhds (x := t) (f := 𝓝 t)).max tendsto_id
  rw [min_self] at hm
  rw [max_self] at hM
  have he : u t = t := by simpa using hu t
  refine ⟨?_,he⟩
  rw [ContinuousAt,he]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hm hM
    (fun s => (hu s).1) (fun s => (hu s).2)

theorem vertical_change {w : ℝ → ℝ} (hd : ∀ z, HasDerivAt J (F z) z)
    (hw : ContinuousAt w t) (hp : 0 < (F (pt (w t) t)).re) :
    ∀ᶠ s in 𝓝 t, (t < s → height J (w s) t < height J (w s) s) ∧
      (s < t → height J (w s) s < height J (w s) t) := by
  choose u hu he using fun s => intermediate (f := height J (w s))
    (d := fun v => (F (pt (w s) v)).re) (fun v => vert (hd _)) t s
  obtain ⟨hc,hu'⟩ := between_tendsto hu
  have hv : ContinuousAt (fun s => pt (w s) (u s)) t :=
    hw.ofReal.add (hc.ofReal.mul_const _)
  have hr : ContinuousAt (fun s => (F (pt (w s) (u s))).re) t :=
    (Complex.continuous_re.comp (diff_field hd).continuous).continuousAt.comp hv
  have hp' : 0 < (F (pt (w t) (u t))).re := by rwa [hu']
  filter_upwards [hr.tendsto.eventually (eventually_gt_nhds hp')] with s hs
  constructor
  · intro h
    exact sub_pos.mp ((he s).symm ▸ mul_pos hs (sub_pos.mpr h))
  intro h
  exact sub_neg.mp ((he s).symm ▸ mul_neg_of_pos_of_neg hs (sub_neg.mpr h))

end Contour

end
end HeatKernel.FirstFoot
