/-
Cut a packet by restricted energy while preserving reflection symmetry.
-/
import PolarHeat.ActiveFrequency
import PolarHeat.OrbitPacket

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

namespace Packet

open scoped Classical
variable (A : Packet V)

def part (R : ι → Factor V) (P : ℝ → Prop) : Packet V where
  S := A.S.filter fun v => P (energy R v)
  c := fun v => if P (energy R v) then A.c v else 0
  even := fun v => by simp only [energy_even R _,A.even _]
  pos := by
    intro v hv
    obtain ⟨hh,hp⟩ := mem_filter.mp hv
    rw [if_pos hp]
    exact A.pos _ hh
  outside := by
    intro v hv
    split
    next h => exact A.outside _ fun he => hv (mem_filter.mpr ⟨he,h⟩)
    rfl

lemma part_mem {P : ℝ → Prop} : v ∈ (A.part R P).S ↔ v ∈ A.S ∧ P (energy R v) :=
  mem_filter

lemma part_symmetric (w : Weyl R) (ha : A.Symmetric R) (P : ℝ → Prop) :
    (A.part R P).Symmetric R := by
  intro i
  apply symmetric_of_pairing
  intro v
  simp only [part,energy_invariant w,A.reflect (ha i)]

lemma part_poly (R : ι → Factor V) (P : ℝ → Prop) (x : V) :
    A.poly x = (A.part R P).poly x + (A.part R (fun t => ¬P t)).poly x := by
  rw [poly,poly,poly,weight,weight,weight]
  simp only [part,sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : P (energy R v) <;> simp [h]

end Packet
end
end PolarHeat.Harmonic
