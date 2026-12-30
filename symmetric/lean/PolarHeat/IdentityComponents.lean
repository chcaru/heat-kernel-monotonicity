/-
The identity components of a compact family of stabilizers have closed graph.
-/
import PolarHeat.FiberSeparation

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

variable [T2Space X] {F : X → Set E} {e : E}

lemma nearby (h : IsCompact {z : X × E | z.2 ∈ F z.1}) {a : X} {U : Set E}
    (ho : IsOpen U) (ha : F a ⊆ U) : ∀ᶠ x in 𝓝 a, F x ⊆ U := by
  let B := {z : X × E | z.2 ∈ F z.1} ∩ Prod.snd ⁻¹' Uᶜ
  have hc : IsClosed (Prod.fst '' B) :=
    ((h.inter_right (ho.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have hn : a ∉ Prod.fst '' B := by
    rintro ⟨⟨x,y⟩,⟨hy,hn⟩,rfl⟩
    exact hn (ha hy)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with x hx y hy
  by_contra hn
  exact hx ⟨(x,y),⟨hy,hn⟩,rfl⟩

theorem compact_identity [T2Space E] [NormalSpace E] (h : IsCompact {z : X × E | z.2 ∈ F z.1})
    (he : ∀ x, e ∈ F x) :
    IsCompact {z : X × E | z.2 ∈ connectedComponentIn (F z.1) e} := by
  refine h.of_isClosed_subset (isClosed_iff_frequently.mpr ?_)
    (fun z hz => connectedComponentIn_subset (F z.1) e (a := z.2) hz)
  rintro ⟨x,y⟩ hh
  have hy : y ∈ F x := h.isClosed.mem_of_frequently_of_tendsto
    (hh.mono fun z hz => connectedComponentIn_subset (F z.1) e (a := z.2) hz) tendsto_id
  by_contra hn
  obtain ⟨U,V,hU,hV,hu,hv,hd,hs⟩ := disjoin (compact_fiber h x) (he x) hy hn
  obtain ⟨⟨a,b⟩,hb,ha,hb'⟩ := (hh.and_eventually
    (((continuous_fst.tendsto (x,y)).eventually (nearby h (hU.union hV) hs)).and
     ((continuous_snd.tendsto (x,y)).eventually (hV.mem_nhds hv)))).exists
  have ht : connectedComponentIn (F a) e ⊆ U :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hd
      ((connectedComponentIn_subset _ _).trans ha) ⟨e,mem_connectedComponentIn (he a),hu⟩
  exact Set.disjoint_left.mp hd (ht hb) hb'
end
end PolarHeat.PolarQuotient
