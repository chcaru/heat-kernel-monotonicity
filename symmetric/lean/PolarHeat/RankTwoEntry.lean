/-
In rank at most two every irreducible entry belongs to the positive list.
-/
import PolarHeat.RankReadings

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

theorem rank_small [FiniteDimensional ℝ V] (h : Module.finrank ℝ V ≤ 2) (c : Cartan R) :
    c.Listed L := by
  cases c with
  | line | triangular | four => exact trivial
  | @a n r M u p =>
    have hn := p.rank
    cases n with
    | zero => omega
    | succ n =>
      rw [simplex_rank p.toFrame] at h
      omega
  | @signed n r s l M f p =>
    rw [square_rank p.toChart] at h
    have hn := p.rank
    exact Or.inl (by omega)
  | exceptional c d _ =>
    rw [e_rank c d] at h
    cases c <;> omega

end
end PolarHeat.Dynkin
