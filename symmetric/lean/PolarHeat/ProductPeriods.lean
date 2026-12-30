/-
An unconditional splitting criterion for the compact cover.
-/
import PolarHeat.CompactPeriods
import PolarHeat.CouplingTheorem
import PolarHeat.FlipSheets

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

def Uncoupled (R : ι → Factor V) (L : Submodule ℤ V) : Prop :=
  L = compactPeriods R L

namespace Uncoupled
variable (h : Uncoupled R L) (p : CentralForm R L)
include h p

omit [Fintype ι] in
theorem no_pair : ¬ Lock R L i j := by
  intro f
  exact f.separate (periods_compact p) ((show L = compactPeriods R L from h).le f.flip)

variable [FiniteDimensional ℝ V]

theorem decomposition : Decomposition R L := by
  have he : Paired R L :=
    ⟨le_antisymm ((show L = compactPeriods R L from h).le.trans
      (periods_compact p).sub_allowed) allowed_le,
      fun _ _ _ e => (h.no_pair p e).elim⟩
  exact he.split p.periods

theorem piece {S : Submodule ℝ V} (hs : S ∈ sectors R L) :
    S = (curved R)ᗮ ∨ ∃ i, S = block R i := by
  rcases (h.decomposition p).factors S hs with he|he|⟨i,j,hf,_⟩
  · exact Or.inl he
  · exact Or.inr he
  exact (h.no_pair p hf).elim

end Uncoupled

end
end PolarHeat.Deck
