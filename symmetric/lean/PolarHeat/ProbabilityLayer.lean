/-
The probability normalization of a manifold heat kernel forces its zero layer to equal one.
-/
import PolarHeat.ConstantLayer
import PolarHeat.MetricBands

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} (D : Spectrum V ι) {r s t : ℝ} {x v : V}

variable [FiniteDimensional ℝ V]

open MeasureTheory

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {L : Submodule ℤ V} {M : LocalFlats X L}
    {K : ℝ → X → X → ℝ}

theorem normalized (a : X) (k : Walk.Kernel μ K)
    (h : ∀ t, 0 < t → M.Profile (K t) (D.profile t)) (x : V) : D.layer 0 x = 1 := by
  rw [D.zero_layer,eq_comm,← sub_eq_zero,← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop 0).and (D.uniform_zero ε hε)).exists
  have hi : Integrable (K t a) μ := by
    by_contra hn
    exact one_ne_zero ((k.unit t ht a).symm.trans (integral_undef hn))
  have ha (y : X) : ‖K t a y - D.layer 0 0‖ ≤ ε := by
    obtain ⟨g,hg,rfl,rfl⟩ := M.joining a y
    obtain ⟨f,hf,v,_,hm⟩ := M.straight hg
    rw [hm 1 ⟨zero_le_one,le_rfl⟩,h t ht _ _ hf,Real.norm_eq_abs]
    exact (he _).le
  have hb := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => K t a y - D.layer 0 0) (Eventually.of_forall ha)
  rw [integral_sub hi (integrable_const _),k.unit t ht,integral_const,probReal_univ,one_smul,
    mul_one] at hb
  rwa [zero_add]

end
end PolarHeat.Spectrum
