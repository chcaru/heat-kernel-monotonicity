/-
An open continuous map from a compact simply connected domain lifts to an open map through any cover.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.Clopen

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A compact simply connected domain mapping openly to the space. -/
def CompactSource (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : SimplyConnectedSpace Y)
    (_ : LocallyPathConnectedSpace Y) (p : Y → X), Continuous p ∧ IsOpenMap p

namespace CompactSource

theorem open_lift {p : Z → X} (hp : IsLocallyInjective p) (hc : Continuous p)
    {f : Y → Z} (hf : Continuous f) (ho : IsOpenMap (p ∘ f)) : IsOpenMap f := by
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨u,hu,hz,hi⟩ := hp (f y)
  have hn : s ∩ f ⁻¹' u ∈ 𝓝 y := (hs.inter (hu.preimage hf)).mem_nhds ⟨hy,hz⟩
  filter_upwards [hu.mem_nhds hz,hc.continuousAt.preimage_mem_nhds
    (ho.image_mem_nhds hn)] with z hzu h
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw.1,hi hw.2 hzu he⟩

theorem up (h : CompactSource X) {p : Z → X} (hp : IsCoveringMap p) (hs : Surjective p) :
    CompactSource Z := by
  obtain ⟨A,_,_,_,_,f,hc,ho⟩ := h
  let a := Classical.arbitrary A
  obtain ⟨z,hz⟩ := hs (f a)
  obtain ⟨g,⟨-,he⟩,-⟩ := hp.existsUnique_continuousMap_lifts ⟨f,hc⟩ a z hz
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,g,g.continuous,
    open_lift hp.isLocalHomeomorph.isLocallyInjective hp.continuous g.continuous ?_⟩
  rw [he]
  exact ho

theorem image (h : CompactSource X) {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f) :
    CompactSource Y := by
  obtain ⟨A,_,_,_,_,p,hp,ha⟩ := h
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,f ∘ p,hf.comp hp,ho.comp ha⟩

theorem compact [T2Space X] [PreconnectedSpace X] (h : CompactSource X) : CompactSpace X := by
  obtain ⟨A,_,_,_,_,p,hp,ha⟩ := h
  have he := IsClopen.eq_univ (s := Set.range p)
    ⟨(isCompact_range hp).isClosed,ha.isOpen_range⟩ (range_nonempty p)
  exact isCompact_univ_iff.mp (he ▸ isCompact_range hp)

end CompactSource
end
end PolarHeat
