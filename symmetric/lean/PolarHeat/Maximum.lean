/-
One-dimensional calculus at a local maximum, including a time
endpoint where the right derivative need not vanish.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



lemma right_nonpos {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a)
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (a + t) ≤ f a) : d ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [hm, self_mem_nhdsWithin] with t ht hp
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show 0 < t from hp).le)
    (sub_nonpos.mpr ht)

lemma second_nonpos {f g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g d 0) (hm : IsLocalMax f 0) : d ≤ 0 := by
  have he := hm.hasDerivAt_eq_zero h.self_of_nhds
  by_contra! hd
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    filter_upwards [hg.tendsto_slope_zero_right.eventually (lt_mem_nhds hd),
      self_mem_nhdsWithin] with t ht hp
    rw [zero_add, he, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0 < t from hp).le)
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt f (g t) t :=
    h.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hs.and h')
  have hm' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0 :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, ⟨hb, hba⟩, hle⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT ha)).and hm').exists
  have hi (x : ℝ) (hx : x ∈ Set.Ioc 0 b) := hbound (Set.Ioc_subset_Ioc_right hba hx)
  have hc : ContinuousOn f (Set.Icc 0 b) := by
    intro x hx
    rcases hx.1.eq_or_lt with heq | hx'
    · subst x
      exact h.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hi x ⟨hx', hx.2⟩).2.continuousAt.continuousWithinAt
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope f g hb hc
    (fun x hx => (hi x ⟨hx.1, hx.2.le⟩).2)
  exact (hi x ⟨hx.1, hx.2.le⟩).1.not_ge
    (heq.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hb.le)))
end
end PolarHeat
