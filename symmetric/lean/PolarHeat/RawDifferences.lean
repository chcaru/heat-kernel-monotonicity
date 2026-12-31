/-
Recover the common type A multiplicity from the metric root set, and conversely forget it.
-/
import PolarHeat.RawSimplex
import PolarHeat.DifferenceMass

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

theorem simplex_support {M : ℝ} (d : TypeA.Family ρ M p R) (h : Arrangement R) :
    Differences (roots R) ρ p := by
  let b := rescale ρ ∘ p
  have e := reciprocal_simplex d.toFrame
  haveI : Nonempty (Fin m) := ⟨⟨0,by have := d.rank;omega⟩⟩
  let T := fun z => ∃ i j, z = b i - b j
  have ht : RootTest T := by
    have ha : ∀ z, T z → T (-z) := by
      rintro _ ⟨i,j,rfl⟩
      exact ⟨j,i,neg_sub ..⟩
    exact ⟨⟨Classical.arbitrary _,Classical.arbitrary _,(sub_self _).symm⟩,
      fun z => ⟨fun hz => by simpa using ha _ hz,ha z⟩⟩
  have hb : ∀ i, T (R i).a := (d.check h.toSimple ht).mpr fun i j => ⟨i,j,difference_eq ..⟩
  intro z
  constructor
  · intro hz
    have : T z := by
      obtain ⟨i,rfl|rfl⟩ := hz
      · exact hb i
      exact (ht.symm _).mpr (hb i)
    obtain ⟨i,j,hij⟩ := this
    exact ⟨i,j,fun he => h.ne hz (by rw [hij,he,sub_self]),hij.trans (difference_eq ..).symm⟩
  rintro ⟨i,j,hij,rfl⟩
  have ha := (d.check h.toSimple (root_or_zero R)).mp
    (fun k => Or.inr ⟨k,Or.inl rfl⟩) i j
  exact ha.resolve_left (by rw [difference_eq]; exact e.ne hij)

end
end PolarHeat.Dynkin
