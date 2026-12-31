/-
Choose one enumeration of the inverses over an open neighbourhood of the base point.
-/
import PolarHeat.SheetTotal

open Filter Metric Bundle Set
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Sheets

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}

structure Branches (p : X → Y) (y : Y) where
  U : Set Y
  q : (p ⁻¹' {y}) → Y → X
  mem : y ∈ U
  base : IsOpen U
  regular : ∀ i, ContinuousOn (q i) U
  sheet : ∀ i, IsOpen (q i '' U)
  enumerate : ∀ z ∈ U, ∃ e : (p ⁻¹' {y}) ≃ (p ⁻¹' {z}), ∀ i, (e i).val = q i z

def branches (c : IsCoveringMap p) (h : Function.Surjective p) (y : Y) :
    Branches p y := by
  haveI : Nonempty (p ⁻¹' {y}) := let ⟨x,hx⟩ := h y; ⟨⟨x,hx⟩⟩
  haveI := (c y).discreteTopology_fiber
  let e := (c y).toTrivialization
  let a := e.toOpenPartialHomeomorph.symm
  refine ⟨e.baseSet,fun i z => a (z,i),(c y).mem_toTrivialization_baseSet,
    e.open_baseSet,?_,?_,?_⟩
  · intro i z hz
    exact ((a.continuousAt (e.mem_target.mpr hz)).comp
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · intro i
    have H : e.baseSet ×ˢ {i} ⊆ a.source := fun _ hz => e.mem_target.mpr hz.1
    have hv := a.isOpen_image_of_subset_source (e.open_baseSet.prod (isOpen_discrete _)) H
    rw [prod_singleton,image_image] at hv
    exact hv
  · intro z hz
    exact ⟨(e.preimageSingletonHomeomorph hz).symm.toEquiv,fun i => rfl⟩

end Sheets
end
end PolarHeat.Riemann
