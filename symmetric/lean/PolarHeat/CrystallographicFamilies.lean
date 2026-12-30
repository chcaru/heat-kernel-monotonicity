/-
Cartan family exhaustion from reflection symmetry, integral pairings and the single B3 multiplicity check.
-/
import PolarHeat.DoubleEnd
import PolarHeat.DCoordinates
import PolarHeat.MiddleDouble
import PolarHeat.SimpleChainEntry
import PolarHeat.IntrinsicESeries

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

/-- Cartan coordinates for every nonempty spanning connected system,
up to the one geometric restriction on multiplicities. -/
theorem System.cartan (h : System R) (t : Signed.Tie R) : Nonempty (Cartan R) := by
  obtain ⟨z,f,hp⟩ := h.classify
  cases hp with
  | line _ ha ht => exact f.line ha ht
  | simple d hn he => exact d.cartan f hn he
  | double d hn he h₂ hu => exact Terminal.cartan f t d hn he h₂ hu
  | triple d he h₃ => exact Grid.rank_two f d he (Or.inr h₃)
  | middle d he ha h₂ hb => exact Grid.F4.middle f d he ha h₂ hb
  | classical d hn => exact d.d_series f hn t
  | exceptional d hl hh => exact d.exceptional f hl hh

end
end PolarHeat.Dynkin
