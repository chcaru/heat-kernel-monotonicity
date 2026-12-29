/-
An explicit nonvanishing eigenfunction at the spectral minimum, without assuming the level occurs in the heat kernel.
-/
import PolarHeat.OrbitPacket

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] {e : ℝ}

theorem Floor.witness (f : Floor L R e) (q : CentralForm R L) (h : Weyl R)
    (hv : integerOn L v) (hne : v ≠ 0) (he : energy R v = e) :
    ∃ p, Test L R e p ∧ 0 < p 0 := by
  let S := {w | integerOn L w ∧ energy R w = e}
  have h₀ : 0 < e := (pow_pos (norm_pos_iff.mpr hne) 2).trans_le ((energy_le R v).trans_eq he)
  have hf : S.Finite := (finite_sublevel R L e).subset fun _ h => ⟨h.1,h.2.le⟩
  have hn (w) (hw : w ∈ S) : -w ∈ S := ⟨stable_neg hw.1,(energy_even R w).trans hw.2⟩
  obtain ⟨A,ha,hc⟩ := Packet.uniform hf hn
  have hs (i : ι) (w : V) (hw : w ∈ A.S) : reflect (R i).a w ∈ A.S := by
    obtain ⟨h₁,h₂⟩ := (ha _).mp hw
    exact (ha _).mpr ⟨stable q i h₁,(energy_invariant h i w).trans h₂⟩
  have H : A.Symmetric R := by
    intro i
    apply A.symmetric_of_pairing
    intro w
    by_cases hw : w ∈ A.S
    · rw [hc _ hw,hc _ (hs _ _ hw)]
    have hn : reflect (R i).a w ∉ A.S := fun he => hw
      (by simpa only [reflect,Mirror.invol] using hs i _ he)
    rw [A.outside _ hw,A.outside _ hn]
  obtain ⟨b,hb,hp⟩ := test_offset f q h (A.periodic_of_integral fun _ hw => ((ha _).mp hw).1) H
    (fun _ hw => ((ha _).mp hw).2) h₀
  refine ⟨_,hp,add_pos_of_pos_of_nonneg ?_ hb⟩
  rw [A.at_zero]
  exact sum_pos (fun _ => A.pos _) ⟨v,(ha _).mpr ⟨hv,he⟩⟩
end
end PolarHeat.Harmonic
