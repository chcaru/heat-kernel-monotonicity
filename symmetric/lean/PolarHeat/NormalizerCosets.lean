/-
Index finite sheets by cosets of an open subgroup of the compact normalizer.
-/
import PolarHeat.CompactStabilizers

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

variable {M}
namespace Isotropy
variable (G : M.Isotropy)

variable (D : M.Isotropy)

def rightCosets : Setoid G.carrier where
  r a b := star a.val * b.val ∈ D.carrier
  iseqv := by
    constructor
    · intro a
      rw [G.left a.2]
      exact D.one
    · intro a b h
      simpa only [star_mul,star_star] using D.inv h
    intro a b c ha hb
    have he := D.mul ha hb
    rwa [mul_assoc,← mul_assoc b.val,G.right b.2,one_mul] at he

theorem cosets_finite (h : IsCompact (G.carrier \ D.carrier)) :
    Finite (Quotient (G.rightCosets D)) := by
  haveI := isCompact_iff_compactSpace.mp G.compact
  haveI : DiscreteTopology (Quotient (G.rightCosets D)) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro q
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    apply isOpen_coinduced.mpr
    have he : Quotient.mk (G.rightCosets D) ⁻¹' {Quotient.mk (G.rightCosets D) a} =
        (fun b : G.carrier => star b.val * a.val) ⁻¹' (G.carrier \ D.carrier)ᶜ := by
      ext b
      rw [mem_preimage,mem_singleton_iff,Quotient.eq,mem_preimage,mem_compl_iff,Set.mem_sdiff]
      simp only [G.mul (G.inv b.2) a.2,true_and,not_not]
      rfl
    change IsOpen (Quotient.mk (G.rightCosets D) ⁻¹' {Quotient.mk (G.rightCosets D) a})
    rw [he]
    exact h.isClosed.isOpen_compl.preimage (by fun_prop)
  exact finite_of_compact_of_discrete

structure Representatives (I : Type) where
  rep : I → H →L[ℝ] H
  mem : ∀ i, rep i ∈ G.carrier
  inj : ∀ i j, star (rep i) * rep j ∈ D.carrier → i = j
  hits : ∀ U ∈ G.carrier, ∃ i, star (rep i) * U ∈ D.carrier

def reps : G.Representatives D (Quotient (G.rightCosets D)) where
  rep i := i.out.val
  mem i := i.out.2
  inj i j h := i.out_eq.symm.trans ((Quotient.sound h).trans j.out_eq)
  hits U hu := ⟨Quotient.mk _ ⟨U,hu⟩,Quotient.exact (Quotient.out_eq (Quotient.mk (G.rightCosets D) ⟨U,hu⟩))⟩
end Isotropy
end SymmetricPair
end
end PolarHeat
