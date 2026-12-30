/-
Separation of distinct sheets makes the finite projection a covering map.
-/
import PolarHeat.FiniteProjection

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

variable {p : Y → X}

omit [TopologicalSpace X] in
lemma separate (h : IsClosed (distinct p)) (y : Y) :
    ∃ U ∈ 𝓝 y, IsOpen U ∧ InjOn p U := by
  have he : (distinct p)ᶜ ∈ 𝓝 (y,y) := h.isOpen_compl.mem_nhds
    (show (y,y) ∉ distinct p from fun e => e.2 rfl)
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨W,hw,ho,hy⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  refine ⟨W,ho.mem_nhds hy,ho,fun a ha b hb he => ?_⟩
  by_contra hn
  exact hs (a := (a,b)) ⟨(hw ha).1,(hw hb).2⟩ ⟨he,hn⟩

theorem covering [Finite I] [Nonempty I] [CompactSpace Y] [T2Space Y] [T2Space X]
    (hp : Continuous p) (h : IsClosed (distinct p)) (a : ∀ x, Nonempty (Indexes I p x)) :
    IsCoveringMap p := by
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro y
  obtain ⟨U,hu,ho,hi⟩ := separate h y
  exact ⟨U,hu,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hp.comp continuous_subtype_val,hi.injective,
      (projection_open hp h a).comp ho.isOpenMap_subtype_val⟩⟩
end
end PolarHeat.PolarQuotient
