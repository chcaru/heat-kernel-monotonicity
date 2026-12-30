/-
The choice of stabilizer adjustment cannot change the class once every self-link is accepted.
-/
import PolarHeat.LinkRule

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

namespace Rule
variable {p} (r : p.Rule)

def relation : Setoid E where
  r a b := ∃ U, p.Link a b U ∧ r.ok a b U
  iseqv := by
    refine ⟨fun a => ⟨1,p.link_refl a,r.self (p.link_refl a)⟩,?_,?_⟩
    · rintro a b ⟨U,h,k⟩
      exact ⟨_,h.symm,r.symm h k⟩
    rintro a b c ⟨U,h,h'⟩ ⟨V,k,k'⟩
    exact ⟨_,h.trans k,r.mul h k h' k'⟩

theorem test (h : p.Link a b U) : r.relation a b ↔ r.ok a b U := by
  refine ⟨?_,fun he => ⟨U,h,he⟩⟩
  rintro ⟨V,hv,he⟩
  have hh := r.mul (h.diff hv) hv (r.self (h.diff hv)) he
  rwa [mul_assoc,p.N.left hv.normal,mul_one] at hh

variable [T2Space E]

theorem closed : IsClosed {z : E × E | r.relation z.1 z.2} := by
  have he : {z : E × E | r.relation z.1 z.2} = Prod.fst '' {z ∈ p.links | r.ok z.1.1 z.1.2 z.2} := by
    ext z
    constructor
    · rintro ⟨U,h,k⟩
      exact ⟨(z,U),⟨h,k⟩,rfl⟩
    rintro ⟨⟨w,U⟩,⟨h,k⟩,rfl⟩
    exact ⟨U,h,k⟩
  rw [he]
  exact (r.yes.image continuous_fst).isClosed

theorem different : IsClosed {z : E × E | p.proj z.1 = p.proj z.2 ∧ ¬ r.relation z.1 z.2} := by
  have he : {z : E × E | p.proj z.1 = p.proj z.2 ∧ ¬r.relation z.1 z.2} =
      Prod.fst '' {z ∈ p.links | ¬ r.ok z.1.1 z.1.2 z.2} := by
    ext z
    constructor
    · rintro ⟨h,hn⟩
      obtain ⟨U,k⟩ := p.link_exists h
      exact ⟨(z,U),⟨k,mt (r.test k).mpr hn⟩,rfl⟩
    rintro ⟨⟨w,U⟩,⟨h,k⟩,rfl⟩
    have hi : p.Link w.1 w.2 U := h
    exact ⟨hi.same,mt (r.test hi).mp k⟩
  rw [he]
  exact (r.no.image continuous_fst).isClosed

def model (I : Type) (h : ∀ x, ∃ u : I → E, (∀ i, p.proj (u i) = x) ∧
    (∀ i j, r.relation (u i) (u j) → i = j) ∧ (∀ a, p.proj a = x → ∃ i, r.relation (u i) a)) :
    Model E X I where
  rel := r.relation
  proj := p.proj
  cont := p.cont
  respects := by rintro a b ⟨_,ha,_⟩; exact ha.same
  closed := r.closed
  separated := r.different
  sheets := h
end Rule
end Frames
end SymmetricPair
end
end PolarHeat
