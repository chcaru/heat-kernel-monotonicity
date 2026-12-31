/-
Every weighted Cartan presentation gives an unweighted entry on the same flat.
-/
import PolarHeat.RootShape

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

theorem shape_exists [FiniteDimensional ℝ V] (h : Arrangement R) (c : Cartan R) :
    Nonempty (Shape (roots R)) := by
  cases c with
  | line d => exact ⟨.low (by rw [square_rank d.toChart];decide)⟩
  | triangular d => exact ⟨.low (triangle_rank d)⟩
  | four d => exact ⟨.four d.toChart (Grid.F4.pattern d h)⟩
  | a d => exact ⟨.simplex d.toFrame (simplex_support d h)⟩
  | signed d => exact ⟨.signed d.toChart (Signed.pattern d h)⟩
  | exceptional c d e => exact ⟨.exceptional c d e.indices⟩

end
end PolarHeat.Dynkin
