/-
Closed identifications on compact parameter spaces give Hausdorff quotients.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

theorem proper_mk [CompactSpace E] (s : Setoid E) (h : IsClosed {p : E × E | s p.1 p.2}) :
    IsProperMap (Quotient.mk s) := by
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,?_,?_⟩
  · intro F hF
    rw [(isQuotientMap_iff_isClosed.mp hq).2]
    have he : Quotient.mk s ⁻¹' (Quotient.mk s '' F) =
        Prod.fst '' ({p : E × E | s p.1 p.2} ∩ (Prod.snd ⁻¹' F)) := by
      ext a
      simp [mem_image,Quotient.eq,and_comm,eq_comm]
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (h.inter (hF.preimage continuous_snd))
  intro y
  obtain ⟨a,rfl⟩ := Quotient.exists_rep y
  have he : Quotient.mk s ⁻¹' {Quotient.mk s a} = (fun x => (x,a)) ⁻¹'
      {p : E × E | s p.1 p.2} := by ext x; simp [Quotient.eq]
  rw [he]
  exact (h.preimage (continuous_id.prodMk continuous_const)).isCompact

theorem hausdorff [CompactSpace E] (s : Setoid E) (h : IsClosed {p : E × E | s p.1 p.2}) :
    T2Space (Quotient s) := by
  have hq := proper_mk s h
  have hh := hq.prodMap hq
  have he : Prod.map (Quotient.mk s) (Quotient.mk s) '' {p : E × E | s p.1 p.2} =
      diagonal (Quotient s) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,hab,e⟩
      rw [← e]
      exact Quotient.sound hab
    intro hxy
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    obtain ⟨b,rfl⟩ := Quotient.exists_rep y
    exact ⟨(a,b),Quotient.exact hxy,rfl⟩
  exact t2_iff_isClosed_diagonal.mpr (he ▸ hh.isClosedMap _ h)
end
end PolarHeat.PolarQuotient
