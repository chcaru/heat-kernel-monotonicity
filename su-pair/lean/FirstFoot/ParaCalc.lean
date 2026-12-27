/-
One-sided growth and the second derivative at a local maximum.
-/
import FirstFoot.ParaLocal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {f g : ℝ → ℝ} {x a : ℝ}

theorem rise (h : HasDerivAt f a x) (ha : 0 < a) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have hh := h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  filter_upwards [hh.eventually (lt_mem_nhds ha),self_mem_nhdsWithin] with y he hy
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr (Set.mem_Ioi.mp hy)),zero_mul,sub_pos] at he
  exact he

theorem curvature (h : IsLocalMax f x) (hd : ∀ y, HasDerivAt f (g y) y)
    (he : HasDerivAt g a x) : g x = 0 ∧ a ≤ 0 := by
  have hx := h.hasDerivAt_eq_zero (hd x)
  refine ⟨hx,?_⟩
  by_contra! ha
  obtain ⟨b,hb,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (rise he ha)
  obtain ⟨y,hy,hf⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Set.Ioo x b from Ioo_mem_nhdsGT hb).and
    (show ∀ᶠ y in 𝓝[>] x, f y ≤ f x from h.filter_mono nhdsWithin_le_nhds)).exists
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g hy.1 hc.continuousOn (fun z _ => hd z)
  have hh : g x < g z := hg ⟨hz.1,hz.2.trans hy.2⟩
  rw [hx,hz',lt_div_iff₀ (sub_pos.mpr hy.1),zero_mul,sub_pos] at hh
  exact hf.not_gt hh

end Parabolic

end
end HeatKernel.FirstFoot
