/-
An interior maximum and its two one-sided derivative signs for an analytic profile.
-/
import ClassicalGroups.LateWave
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.MeanValue

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {f : ℝ → ℝ}

theorem interior_peak (hf : ContinuousOn f (Set.Ioi 0)) (hp : ∀ t, 0 < t → 0 < f t)
    (hz : Tendsto f (𝓝[>] 0) (𝓝 0)) (hd : ∀ᶠ t in atTop, deriv f t < 0) :
    ∃ τ ∈ Set.Ioi (0:ℝ), IsMaxOn f (Set.Ioi 0) τ := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hd
  let c := max 1 b
  have hc : 0 < c := lt_max_of_lt_left zero_lt_one
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f c := hz.eventually (gt_mem_nhds (hp c hc))
  obtain ⟨a,ha,hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨p,hp',hp''⟩ := exists_between (lt_min (show 0 < a from ha) hc)
  have hs : p < c := lt_of_lt_of_le hp'' (min_le_right _ _)
  have hh : Set.Icc p c ⊆ Set.Ioi 0 := fun y hy => lt_of_lt_of_le hp' hy.1
  obtain ⟨τ,hτ,ht⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs.le)
    (hf.mono hh)
  refine ⟨τ,hh hτ,?_⟩
  have hm : f c ≤ f τ := ht (Set.right_mem_Icc.mpr hs.le)
  intro x hx
  rcases lt_or_ge x p with h|h
  · exact (show f x < f c from hl ⟨hx,h.trans (hp''.trans_le (min_le_left _ _))⟩).le.trans hm
  rcases le_or_gt x c with h'|h'
  · exact ht ⟨h,h'⟩
  have hD : StrictAntiOn f (Set.Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici c) (hf.mono fun _ hy => lt_of_lt_of_le hc hy)
    exact fun y hy => hb y (le_trans (le_max_right 1 b) (interior_subset hy))
  exact (hD Set.self_mem_Ici h'.le h').le.trans hm

theorem isolated (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    (hd : ∀ᶠ t in atTop, deriv f t < 0) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ t in 𝓝[≠] τ, deriv f t ≠ 0 := by
  by_contra h
  push Not at h
  have he := hf.deriv.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const isPreconnected_Ioi ht h
  obtain ⟨t,hd',ht'⟩ := (hd.and (eventually_gt_atTop 0)).exists
  exact hd'.ne (he ht')


theorem peak_sides (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    (hd : ∀ᶠ t in atTop, deriv f t < 0) {τ : ℝ} (ht : 0 < τ)
    (hm : IsMaxOn f (Set.Ioi 0) τ) :
    deriv f τ = 0 ∧
    (∀ᶠ t in 𝓝[<] τ, 0 < deriv f t ∧ f t < f τ) ∧
    (∀ᶠ t in 𝓝[>] τ, deriv f t < 0 ∧ f t < f τ) := by
  refine ⟨(hm.isLocalMax (lt_mem_nhds ht)).deriv_eq_zero,?_,?_⟩
  · have hh : ∀ᶠ t in 𝓝[<] τ, deriv f t ≠ 0 :=
      (isolated hf hd ht).filter_mono (nhdsWithin_mono _ (fun _ hx => (show _ < τ from hx).ne))
    obtain ⟨a,ha,hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
    filter_upwards [Ioo_mem_nhdsLT (max_lt (show a < τ from ha) ht)] with t h
    have hat : a < t := (le_max_left _ _).trans_lt h.1
    have ht' : 0 < t := (le_max_right _ _).trans_lt h.1
    have hD : Set.Icc t τ ⊆ Set.Ioi 0 := fun _ hy => ht'.trans_le hy.1
    have hp : 0 < deriv f t := by
      by_contra! h'
      have hh' : StrictAntiOn f (Set.Icc t τ) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc t τ) (hf.continuousOn.mono hD)
        intro s hs
        rw [interior_Icc] at hs
        by_contra! hi
        obtain ⟨x,hx,hz⟩ := isPreconnected_Ico.intermediate_value
          (show t ∈ Set.Ico t τ from ⟨le_rfl,h.2⟩) ⟨hs.1.le,hs.2⟩
          (hf.deriv.continuousOn.mono (fun _ hx => ht'.trans_le hx.1)) ⟨h',hi⟩
        exact hl ⟨hat.trans_le hx.1,hx.2⟩ hz
      exact (hh' (Set.left_mem_Icc.mpr h.2.le) (Set.right_mem_Icc.mpr h.2.le) h.2).not_ge (hm ht')
    exact ⟨hp,lt_of_le_of_ne (hm ht') fun he =>
      hp.ne' ((show IsMaxOn f (Set.Ioi 0) t from fun _ hx => (hm hx).trans_eq he.symm).isLocalMax
        (lt_mem_nhds ht')).deriv_eq_zero⟩
  · have hh : ∀ᶠ t in 𝓝[>] τ, deriv f t ≠ 0 :=
      (isolated hf hd ht).filter_mono (nhdsWithin_mono _ (fun _ hx => (show τ < _ from hx).ne'))
    obtain ⟨b,hb,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    filter_upwards [Ioo_mem_nhdsGT (show τ < b from hb)] with t h
    have hD : Set.Icc τ t ⊆ Set.Ioi 0 := fun _ hy => ht.trans_le hy.1
    have hp : deriv f t < 0 := by
      by_contra! h'
      have hh' : StrictMonoOn f (Set.Icc τ t) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc τ t) (hf.continuousOn.mono hD)
        intro s hs
        rw [interior_Icc] at hs
        by_contra! hi
        obtain ⟨x,hx,hz⟩ := isPreconnected_Ioo.intermediate_value
          (show s ∈ Set.Ioo τ b from ⟨hs.1,hs.2.trans h.2⟩) h
          (hf.deriv.continuousOn.mono (fun _ hx => ht.trans hx.1)) ⟨hi,h'⟩
        exact hr hx hz
      exact (hh' (Set.left_mem_Icc.mpr h.1.le) (Set.right_mem_Icc.mpr h.1.le) h.1).not_ge
        (hm (ht.trans h.1))
    exact ⟨hp,lt_of_le_of_ne (hm (ht.trans h.1)) fun he =>
      hp.ne ((show IsMaxOn f (Set.Ioi 0) t from fun _ hx => (hm hx).trans_eq he.symm).isLocalMax
        (lt_mem_nhds (ht.trans h.1))).deriv_eq_zero⟩
end
end HeatKernel.FirstFoot.Transitions
