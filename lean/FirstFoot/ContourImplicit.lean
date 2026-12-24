/-
A continuous choice on a regular level is differentiable. Use a horizontal mean value.
-/
import FirstFoot.ContourGraph

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

theorem intermediate {f d : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (d u) u) (a b : ℝ) :
    ∃ u ∈ [[a,b]], f b - f a = d u * (b-a) := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f d h
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
    exact ⟨u,mem_uIcc.mpr (Or.inl (Ioo_subset_Icc_self hu)),
      ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · exact ⟨a,left_mem_uIcc,by simp [h]⟩
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f d h
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  refine ⟨u,mem_uIcc.mpr (Or.inr (Ioo_subset_Icc_self hu)),?_⟩
  linarith only [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]

variable {J F : ℂ → ℂ} {x : ℝ → ℝ} {t : ℝ}

theorem implicit_deriv (hd : ∀ z, HasDerivAt J (F z) z) (hc : ContinuousAt x t)
    (hl : ∀ᶠ s in 𝓝 t, (J (pt (x s) s)).im = 0)
    (hp : (F (pt (x t) t)).im ≠ 0) :
    HasDerivAt x (-(F (pt (x t) t)).re/(F (pt (x t) t)).im) t := by
  have hf : Continuous F := by
    have hj : Differentiable ℂ J := fun z => (hd z).differentiableAt
    rw [show F = deriv J by funext z; exact (hd z).deriv.symm]
    exact hj.deriv.continuous
  choose u hu he using fun s => intermediate
    (f := fun y => (J (pt y s)).im) (d := fun y => (F (pt y s)).im)
    (fun y => hor (hd _)) (x t) (x s)
  have ht : Tendsto u (𝓝 t) (𝓝 (x t)) := by
    have hh : Tendsto (fun _ => x t) (𝓝 t) (𝓝 (x t)) := tendsto_const_nhds
    have hm := hh.min hc.tendsto
    have hM := hh.max hc.tendsto
    rw [min_self] at hm
    rw [max_self] at hM
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hm hM (f := u)
      (fun s => (hu s).1) (fun s => (hu s).2)
  have hv : Tendsto (fun s => (F (pt (u s) s)).im) (𝓝 t) (𝓝 (F (pt (x t) t)).im) := by
    have hz : Tendsto (fun s => pt (u s) s) (𝓝 t) (𝓝 (pt (x t) t)) :=
      ht.ofReal.add (tendsto_id.ofReal.mul_const _)
    exact (Complex.continuous_im.comp hf).continuousAt.tendsto.comp hz
  have hq := (vert (hd (pt (x t) t))).tendsto_slope
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hq.neg.div (hv.mono_left nhdsWithin_le_nhds) hp).congr' ?_
  filter_upwards [(show ∀ᶠ s in 𝓝[≠] t, s ≠ t from self_mem_nhdsWithin),
    hl.filter_mono nhdsWithin_le_nhds,
    (hv.eventually (eventually_ne_nhds hp)).filter_mono nhdsWithin_le_nhds] with s hs hl' hn
  have hd' := he s
  rw [hl'] at hd'
  simp only [slope_def_field,hl.self_of_nhds,Pi.div_apply]
  have := sub_ne_zero.mpr hs
  field_simp
  linarith only [hd']

end Contour

end
end HeatKernel.FirstFoot
