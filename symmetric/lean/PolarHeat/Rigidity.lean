/-
Time quantifiers. Accumulation in the open interval is handled by
analyticity. The two ends are handled separately. For a dual pair,
only equality of the zero sets under inversion is required.
-/
import PolarHeat.Leading

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



variable {ι κ : Type*}

/-- In particular applies to combinations of derivatives at different points,
provided their signed coefficients are grouped at equal rates. -/
lemma HeatSeries.late (D : HeatSeries ι) (h : ¬ ∀ t, 0 < t → D.value t = 0) :
    ∀ᶠ t in atTop, D.value t ≠ 0 := by
  rcases D.sign with hz | hn | hp
  · exact (h hz).elim
  · exact hn.mono fun _ ht => ht.ne
  · exact hp.mono fun _ ht => ht.ne'

theorem HeatSeries.rigidity (D : HeatSeries ι)
    (h : ∃ᶠ t in atTop, D.value t = 0) : ∀ t, 0 < t → D.value t = 0 :=
  by_contra fun hn => h (D.late hn)

/-- A one-sided short-time exclusion plus absolute spectral convergence
gives a finite exceptional set, including the possibility of no exceptions. -/
theorem HeatSeries.finite_zeros (D : HeatSeries ι)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), D.value t ≠ 0) :
    {t | 0 < t ∧ D.value t = 0}.Finite := by
  obtain ⟨a, ha, h0⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < a at ha
  have hn : ¬ ∀ t, 0 < t → D.value t = 0 := by
    intro he
    obtain ⟨x, hx, hxa⟩ := exists_between ha
    exact h0 (show x ∈ Set.Ioo 0 a from ⟨hx, hxa⟩) (he x hx)
  obtain ⟨b, h1⟩ := eventually_atTop.mp (D.late hn)
  by_contra hinf
  have hi : {t | 0 < t ∧ D.value t = 0} ⊆ Set.Icc a b := by
    rintro t ⟨ht, e⟩
    exact ⟨le_of_not_gt (fun h => h0 (show t ∈ Set.Ioo 0 a from ⟨ht, h⟩) e),
      le_of_not_gt (fun h => h1 t h.le e)⟩
  obtain ⟨x, hx, he⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hi
  have hz : ∃ᶠ t in 𝓝[≠] x, D.value t = 0 :=
    (accPt_iff_frequently_nhdsNE.mp he).mono fun _ hy => hy.2
  have hs := D.analytic.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const isPreconnected_Ioi (ha.trans_le hx.1) hz
  exact hn fun _ ht => hs ht

theorem HeatSeries.finite_of_dual (D : HeatSeries ι) (F : HeatSeries κ)
    (h : ∀ t, 0 < t → (D.value t = 0 ↔ F.value t⁻¹ = 0))
    (hn : ¬ ∀ t, 0 < t → F.value t = 0) :
    {t | 0 < t ∧ D.value t = 0}.Finite := by
  refine D.finite_zeros ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually (F.late hn)]
    with t ht he
  exact fun e => he ((h t ht).mp e)

theorem HeatSeries.dual_vanishing (D : HeatSeries ι) (F : HeatSeries κ)
    (h : ∀ t, 0 < t → (D.value t = 0 ↔ F.value t⁻¹ = 0))
    {S : Set ℝ} (hi : S.Infinite) (hz : ∀ t ∈ S, 0 < t ∧ D.value t = 0) :
    ∀ a, F.mass a = 0 := by
  rw [← F.zero_iff]
  by_contra hn
  exact hi ((D.finite_of_dual F h hn).subset (fun t ht => hz t ht))
end
end PolarHeat
