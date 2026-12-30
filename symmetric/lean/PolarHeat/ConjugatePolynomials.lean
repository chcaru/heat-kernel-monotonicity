/-
The monic family intertwines complex conjugation and taking the dominant negative.
-/
import PolarHeat.NegativeOrbit
import PolarHeat.SpectralReconstruction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

namespace Family

variable (P : Family R L q)

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] {d : ι → ℕ}

theorem conjugate (p : CentralForm R L) (f : Oriented R q) (hn : Natural R d)
    (hu : u ∈ Weights R L q) (hv : v ∈ Weights R L q) (ho : v ∈ orbit R (-u)) :
    star (P.poly u) = P.poly v := by
  classical
  have he := orbit_energy f.inv ho
  rw [energy_even] at he
  letI := (level_finite R L q (rate (energy R u))).fintype
  let j : Level R L q (rate (energy R u)) := ⟨v,hv,congrArg rate he⟩
  have hh := (eigenspace_mem.mp (P.member p hu)).conj
  rw [P.recover p f hn hh,sum_eq_single j]
  · have hj := (P.spec _ hu).extract_conj p f he.ge
    rw [if_pos ho] at hj
    change extract v (star (monic R u _)) • P.poly v = _
    rw [hj,one_smul]
  · intro i _ hne
    have hi := (P.spec _ hu).extract_conj p f (rate_injective i.property.2).ge
    have hx : i.val ∉ orbit R (-u) := by
      intro hh
      rw [← orbit_eq ho] at hh
      obtain ⟨g,hg⟩ := hh
      change g.val v = i.val at hg
      have hz := hv.2.unique p f hv.1 g (hg.symm ▸ i.property.1.2)
      exact hne (Subtype.ext (hg.symm.trans hz))
    rw [if_neg hx] at hi
    exact (congrArg (· • P.poly i.val) hi).trans (zero_smul ..)
  simp

end Family

end
end PolarHeat.Harmonic
