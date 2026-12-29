/-
Identify the metric quotient with the coordinate torus. No change of distance is made.
-/
import PolarHeat.FlatFactor
import PolarHeat.FlatMetric

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section



open UnitAddTorus Module MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : Basis ι ℝ V) {s t : ℝ}


lemma from_lift (x : V) :
    wrap b (lift (periods b) (proj (periods b) x)) = wrap b x := by
  apply (wrap_eq b ..).mpr
  exact proj_eq.mp (short_lift (proj (periods b) x)).choose_spec.1.symm

def coords : Flat (periods b) ≃ₜ UnitAddTorus ι := by
  let F := wrap b ∘ lift (periods b)
  have e : F ∘ proj (periods b) = wrap b := funext (from_lift b)
  have h : Function.Bijective F := by
    constructor
    · intro x y he
      have hy := proj_eq.mpr ((wrap_eq b ..).mp he)
      exact (short_lift y).choose_spec.1.symm.trans
        (hy.trans (short_lift x).choose_spec.1) |>.symm
    · exact Function.Surjective.of_comp (g := proj (periods b))
        (e.symm ▸ (wrap_quotient b).surjective)
  let E := Equiv.ofBijective F h
  have i : E.symm ∘ wrap b = proj (periods b) := by
    rw [← e]
    exact funext fun x => E.symm_apply_apply _
  have u : Topology.IsQuotientMap (proj (periods b)) :=
    QuotientAddGroup.isQuotientMap_mk _
  refine ⟨E,u.continuous_iff.mpr ?_,(wrap_quotient b).isQuotientMap.continuous_iff.mpr ?_⟩
  · exact show Continuous (F ∘ proj (periods b)) from e.symm ▸ (wrap_quotient b).continuous
  · exact show Continuous (E.symm ∘ wrap b) from i.symm ▸ u.continuous

theorem coord_proj (x : V) : coords b (proj (periods b) x) = wrap b x := from_lift b x

theorem coord_sub (x y : Flat (periods b)) :
    coords b (x-y) = coords b x - coords b y := by
  obtain ⟨u,rfl,_⟩ := short_lift x
  obtain ⟨v,rfl,_⟩ := short_lift y
  rw [← map_sub,coord_proj,coord_proj,coord_proj,wrap_sub]


lemma coord_inverse (x : Flat (periods b)) (u : UnitAddTorus ι) :
    (coords b).symm (coords b x + u) = x + (coords b).symm u := by
  apply (coords b).injective
  rw [Homeomorph.apply_symm_apply]
  have h := coord_sub b (x + (coords b).symm u) x
  rw [add_sub_cancel_left,Homeomorph.apply_symm_apply] at h
  rw [add_comm,← sub_add_cancel (coords b (_ + _)) (coords b x),← h]

variable [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))]

def law : Measure (Flat (periods b)) := volume.map (coords b).symm

instance prob : IsProbabilityMeasure (law b) :=
  Measure.isProbabilityMeasure_map (coords b).symm.measurable.aemeasurable

instance support : (law b).IsOpenPosMeasure := by
  constructor
  intro U ho hu
  rw [law,Measure.map_apply (coords b).symm.measurable ho.measurableSet]
  exact (ho.preimage (coords b).symm.continuous).measure_pos volume
    (hu.preimage (coords b).symm.surjective) |>.ne'

lemma translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Flat (periods b)) (f : Flat (periods b) → E) :
    ∫ y,f y ∂law b = ∫ u,f (x + (coords b).symm u) := by
  rw [law,show ⇑(coords b).symm = ⇑(coords b).symm.toMeasurableEquiv from rfl,integral_map_equiv]
  rw [← integral_add_left_eq_self (fun u => f ((coords b).symm.toMeasurableEquiv u)) (coords b x)]
  change (∫ u,f ((coords b).symm (coords b x + u))) = ∫ u,f (x + (coords b).symm u)
  simp only [coord_inverse]
end
end PolarHeat.FlatLaw
