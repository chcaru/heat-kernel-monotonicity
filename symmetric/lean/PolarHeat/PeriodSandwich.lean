/-
Derive the period inclusions and all affine wall Neumann conditions from the metric and root rotations.
-/
import PolarHeat.JacobiPeriods
import PolarHeat.RootInvariance
import PolarHeat.PanelDerivatives

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


lemma integral_sine {u : ℝ} (he : sin (π*u) = 0) : ∃ k : ℤ, u = k := by
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp he
  rw [mul_comm] at hk
  exact ⟨k,(mul_left_cancel₀ pi_pos.ne' hk).symm⟩

lemma reflected_axis (x : V) : (Mirror.mk x 0).linear x = -x := by
  by_cases h : x = 0
  · simp [h]
  rw [Mirror.linear_eq,real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),two_smul,
    sub_add_cancel_left]

namespace MetricRoots
variable (g : MetricRoots X R L)
include g

lemma coroot_period (i : ι) : corootOf (R i).a ∈ L := by
  obtain ⟨u,-,-,-,-,h,he⟩ := (g.rot i).orbit
  have hc := (he (axis R i)).symm.trans (h 1 _ (real_inner_self_eq_norm_sq _))
  rw [reflected_axis] at hc
  have hh := g.complete.period_of_eq _ _ hc
  rw [sub_neg_eq_add,← two_smul ℝ,axis,smul_smul,← div_eq_mul_inv] at hh
  exact hh

lemma upper_period (i : ι) (hi : 0 < (R i).m) : integerOn L (R i).a := by
  intro z hz
  apply integral_sine
  by_contra hn
  obtain ⟨v,hv⟩ := g.D.J.defect i hi hn
  have he : g.T.chart z = g.T.pole := by
    simpa [g.M.center _ _ g.T.mem] using (g.M.period _ _ g.T.mem z z hz).symm
  exact hv.not_ge (g.D.no_defect he v)

theorem central (s : Simple R) (nz : ∀ i, (R i).a ≠ 0) : CentralForm R L := by
  refine ⟨s,nz,Submodule.span_le.mpr ?_,fun i => g.upper_period i (s.positive i)⟩
  rintro _ ⟨i,rfl⟩
  exact g.coroot_period i

variable [CompactSpace X] {K : ℝ → X → X → ℝ}

lemma wall (k : Canonical K) (c : CentralForm R L) (i : ι) {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ (onFlat g.T K t) x) (hs : (R i).Singular x) :
    fderiv ℝ (onFlat g.T K t) x (R i).a = 0 := by
  obtain ⟨m,hm⟩ := integral_sine hs
  let w := Mirror.mk (R i).a ((m:ℝ) * (2/‖(R i).a‖^2))
  refine w.normal_deriv hd ?_ ?_
  · intro y
    have hl : w.k • w.n ∈ L := by
      change ((m:ℝ) * (2/‖(R i).a‖^2)) • (R i).a ∈ L
      rw [mul_smul,Int.cast_smul_eq_zsmul]
      exact L.smul_mem _ (g.coroot_period i)
    refine Eq.trans ?_ (g.invariant k c i ht y)
    unfold onFlat
    rw [Mirror.flip,← sub_neg_eq_add,g.M.period _ _ g.T.mem _ _ (L.neg_mem hl)]
    rfl
  have h₀ := norm_ne_zero_iff.mpr (c.nonzero i)
  simp only [w,Mirror.cut,hm]
  field_simp

end MetricRoots
end
end PolarHeat
