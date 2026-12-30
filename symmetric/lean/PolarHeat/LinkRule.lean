/-
Compact link data and a selection rule closed on both sides in that space.
-/
import PolarHeat.FrameLinks

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M} {E X I : Type} [TopologicalSpace E] [TopologicalSpace X]
namespace Frames
variable (p : M.Frames E X) {a b c : E}

abbrev Triples (E H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  (E × E) × (H →L[ℝ] H)

def links : Set (Triples E H) := {z | p.Link z.1.1 z.1.2 z.2}

theorem compact [T2Space X] : IsCompact p.links := by
  let f : Triples E H → Triples E H := fun z =>
    (z.1,star (p.g z.1.1) * z.2 * p.g z.1.2)
  have hf : Continuous f := by
    have := p.continuous
    unfold f
    fun_prop
  let A := {z : Triples E H | z.2 ∈ (p.stab (p.proj z.1.1)).carrier}
  have hc : IsClosed {z : Triples E H | p.proj z.1.1 = p.proj z.1.2} :=
    isClosed_eq (p.cont.comp (continuous_fst.comp continuous_fst))
      (p.cont.comp (continuous_snd.comp continuous_fst))
  have he : p.links = (f '' A ∩ {z | p.proj z.1.1 = p.proj z.1.2}) ∩
      Prod.snd ⁻¹' p.N.carrier := by
    ext ⟨⟨a,b⟩,W⟩
    constructor
    · intro h
      change p.Link a b W at h
      obtain ⟨hh,hn,V,hv,rfl⟩ := h
      exact ⟨⟨⟨((a,b),V),hv,rfl⟩,hh⟩,hn⟩
    rintro ⟨⟨⟨⟨⟨a',b'⟩,V⟩,hv,e⟩,hh⟩,hn⟩
    simp only [f,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact ⟨hh,hn,V,hv,rfl⟩
  rw [he]
  exact (((p.graph.image hf).inter_right hc).inter_right
    (p.N.compact.isClosed.preimage continuous_snd))

structure Rule where
  ok : E → E → (H →L[ℝ] H) → Prop
  self : ∀ {a U}, p.Link a a U → ok a a U
  symm : ∀ {a b U}, p.Link a b U → ok a b U → ok b a (star U)
  mul : ∀ {a b c U V}, p.Link a b U → p.Link b c V → ok a b U → ok b c V → ok a c (U*V)
  yes : IsCompact {z ∈ p.links | ok z.1.1 z.1.2 z.2}
  no : IsCompact {z ∈ p.links | ¬ok z.1.1 z.1.2 z.2}
end Frames
end SymmetricPair
end
end PolarHeat
