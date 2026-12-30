/-
From geometric pair flips to a fork of equal sphere factors.
-/
import PolarHeat.SphereThreeLifts
import PolarHeat.ComponentLattice

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Flips

variable (p : Periods R L Q) (hc : ∀ j, Together R L i j) (hs : axis R i ∉ L)
    (hm : ∀ j, (R j).m = (R i).m)
include p hc hm

omit [Fintype ι] in
theorem matching {a b : ι} (hab : a ≠ b) :
    Match R a b ∧ axis R a + axis R b ∈ L := by
  have he := (((hc a).symm.trans (hc b)).adjacent p).resolve_left hab
  exact ⟨⟨hab,he.left,he.right,he.length,(hm a).trans (hm b).symm⟩,he.flip⟩

include hs in
omit [Fintype ι] in
theorem fork (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fork R L i j k := by
  obtain ⟨ha,hb⟩ := matching p hc hm hij
  obtain ⟨ha',hb'⟩ := matching p hc hm hik
  exact ⟨⟨ha,hb,hs⟩,⟨ha',hb',hs⟩,hjk⟩

end Flips

end
end PolarHeat.Deck
