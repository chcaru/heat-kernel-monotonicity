/-
Average over a bounded fundamental parallelepiped. No wall values are deleted from the integration domain.
-/
import PolarHeat.MinimumTest
import PolarHeat.FlatHomeo

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

open MeasureTheory Module

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V} {f g : V → ℝ}

/-- A compactly supported averaging measure on the vector space. -/
structure Average (L : Submodule ℤ V) (μ : Measure V) (K : Set V) : Prop where
  compact : IsCompact K
  carries : ∀ᵐ x ∂μ, x ∈ K
  shift : ∀ f : V → ℝ, Continuous f → Periodic L f → ∀ a, (∫ x,f (x+a) ∂μ) = ∫ x,f x ∂μ

variable [FiniteDimensional ℝ V] {n : ℕ} (b : Basis (Fin n) ℝ V)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

def regionLaw := density b • (volume : Measure V).restrict (ZSpan.fundamentalDomain b)

lemma chart_mean (F : UnitAddTorus (Fin n) → ℂ) :
    (∫ x,F (wrap b x) ∂regionLaw b) = ∫ y,F y := by
  rw [mean b F,regionLaw,integral_smul_nnreal_measure];rfl

omit [MeasurableSpace V] [BorelSpace V] in
lemma compact_region : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
  (ZSpan.fundamentalDomain_isBounded b).isCompact_closure

lemma on_region (hf : Continuous f) : Integrable f (regionLaw b) :=
  ((hf.continuousOn.integrableOn_compact (μ := volume) (compact_region b)).mono_set
    subset_closure).smul_measure (c := density b) (by simp)

lemma region_shift (hf : Continuous f) (hp : Periodic (periods b) f) (a : V) :
    (∫ x,f (x+a) ∂regionLaw b) = ∫ x,f x ∂regionLaw b := by
  let F := fun y => (f (Function.surjInv (wrap_quotient b).surjective y) : ℂ)
  have hF (x : V) : F (wrap b x) = f x := by
    let y := Function.surjInv (wrap_quotient b).surjective (wrap b x)
    have he : wrap b y = wrap b x := Function.surjInv_eq ..
    have h := hp y _ ((wrap_eq b ..).mp he)
    rw [sub_sub_cancel] at h
    exact congrArg Complex.ofReal h.symm
  have hg := chart_mean b (fun y => F (wrap b a + y))
  rw [integral_add_left_eq_self,← chart_mean b F] at hg
  have he (x : V) : wrap b a + wrap b x = wrap b (x+a) := by
    ext1 i
    change (chart b a i : UnitAddCircle) + (chart b x i : UnitAddCircle) = _
    simp [wrap,add_comm]
  simp_rw [he,hF] at hg
  apply Complex.ofReal_injective
  change Complex.ofRealCLM _ = Complex.ofRealCLM _
  have hc : Continuous (fun x => f (x+a)) := hf.comp (continuous_id.add continuous_const)
  rw [← Complex.ofRealCLM.integral_comp_comm (on_region b hc),← Complex.ofRealCLM.integral_comp_comm (on_region b hf)]
  exact hg

lemma total_region : IsProbabilityMeasure (regionLaw b) := by
  haveI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have h := chart_mean b (fun _ => 1)
  rw [isProbabilityMeasure_iff_real]
  simpa using congrArg Complex.re h

theorem exists_average (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (μ : Measure V) (_ : IsProbabilityMeasure μ) (K : Set V), Average L μ K := by
  obtain ⟨d,a,rfl⟩ := basis_of_periods L
  refine ⟨regionLaw a,total_region a,_,compact_region a,?_,fun _ => region_shift a⟩
  apply Measure.ae_smul_measure
  exact (ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet a)).mono
    fun _ h => subset_closure h
end
end PolarHeat.Harmonic
