/-
Separate distinct components of a compact fiber by open neighborhoods covering the fiber.
-/
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Clopen

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

variable [T2Space E] [NormalSpace E] {s : Set E} {x y : E}

theorem disjoin (hs : IsCompact s) (hx : x ∈ s) (hy : y ∈ s)
    (hn : y ∉ connectedComponentIn s x) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V ∧ s ⊆ U ∪ V := by
  let a : s := ⟨x,hx⟩
  let b : s := ⟨y,hy⟩
  haveI := isCompact_iff_compactSpace.mp hs
  have hh : b ∉ connectedComponent a := by
    rw [connectedComponentIn_eq_image hx] at hn
    exact fun h => hn ⟨b,h,rfl⟩
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter,not_forall] at hh
  obtain ⟨⟨S,hS,ha⟩,hb⟩ := hh
  have hc := (hS.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hd := (hS.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have he : Disjoint (Subtype.val '' S) (Subtype.val '' Sᶜ) := by
    exact Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨U,V,hU,hV,h₁,h₂,h⟩ := normal_separation hc hd he
  refine ⟨U,V,hU,hV,h₁ ⟨a,ha,rfl⟩,h₂ ⟨b,hb,rfl⟩,h,?_⟩
  intro z hz
  by_cases hw : (⟨z,hz⟩ : s) ∈ S
  · exact Or.inl (h₁ ⟨_,hw,rfl⟩)
  exact Or.inr (h₂ ⟨⟨z,hz⟩,hw,rfl⟩)

variable [T2Space X] {F : X → Set E}

omit [NormalSpace E] [T2Space E] in
lemma compact_fiber (h : IsCompact {z : X × E | z.2 ∈ F z.1}) (a : X) : IsCompact (F a) := by
  have he : F a = Prod.snd '' ({z : X × E | z.2 ∈ F z.1} ∩ Prod.fst ⁻¹' {a}) := by
    ext b
    simp
  rw [he]
  exact (h.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
end
end PolarHeat.PolarQuotient
