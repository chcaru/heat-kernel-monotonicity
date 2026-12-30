/-
Triviality of a connected parameterization over a space with pointed sections for all covering maps.
-/
import PolarHeat.PolarCoverModel
import Mathlib.Topology.Homotopy.Lifting

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

/-- A pointed section for every covering. -/
def Sections (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {p : Y → X}, IsCoveringMap p →
    ∀ y : Y, ∃ f : X → Y, Continuous f ∧ p ∘ f = id ∧ f (p y) = y

theorem Sections.of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    Sections X := by
  intro Y _ p hp y
  obtain ⟨f,⟨ha,hf⟩,_⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p y) y rfl
  exact ⟨f,f.continuous,hf,ha⟩

lemma Sections.trivial (h : Sections X) [PreconnectedSpace E] {p : Y → X}
    (hp : IsCoveringMap p) {g : E → Y} (hg : Continuous g) {x y : E}
    (he : p (g x) = p (g y)) : g x = g y := by
  obtain ⟨f,hf,hs,ha⟩ := h hp (g x)
  have hi : f ∘ p ∘ g = g :=
    hp.eq_of_comp_eq (hf.comp (hp.continuous.comp hg)) hg
      (by rw [← Function.comp_assoc,hs,id_comp]) x ha
  exact ha.symm.trans ((congrArg f he).trans (congrFun hi y))

theorem Model.identify (m : Model E X I) [CompactSpace E] [PreconnectedSpace E]
    [T2Space X] [Finite I] [Nonempty I] (h : Sections X)
    {a b : E} (he : m.proj a = m.proj b) : m.rel a b :=
  m.lift_eq.mp (h.trivial m.cover m.quotient.continuous he)
end
end PolarHeat.PolarQuotient
