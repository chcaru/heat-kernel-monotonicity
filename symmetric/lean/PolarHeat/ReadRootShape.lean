/-
Recover enough weighted Cartan data from each individual unweighted entry to read both signs of the classification.
-/
import PolarHeat.EveryRootShape
import PolarHeat.CyclicListed
import PolarHeat.CrystallographicFamilies

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

theorem Shape.read [FiniteDimensional ℝ V] (h : System R) (t : Signed.Tie R)
    (g : CentralForm R L) (k : Shape (roots R)) {degree : ℕ}
    (hd : degree = Nat.card (L ⧸ (corootSpan R).comap L.subtype)) :
    ∃ c : Cartan R, c.Listed L ↔ k.Listed L degree := by
  cases k with
  | low e =>
    obtain ⟨c⟩ := h.cartan t
    exact ⟨c,iff_true_intro (rank_small e c)⟩
  | @simplex m ρ p d e =>
    obtain ⟨M,f⟩ := e.family h.toArrangement d
    refine ⟨.a f,?_⟩
    rw [f.listed g,hd,f.lattice h.toSimple]
    rfl
  | signed d e => exact e.read d h t g
  | four d e =>
    obtain ⟨s,l,f⟩ := e.family d h.toArrangement
    exact ⟨.four f,Iff.rfl⟩
  | exceptional c d e =>
    obtain ⟨M,f⟩ := EShapes.restricted h.toArrangement d e c
    exact ⟨.exceptional c d f,Iff.rfl⟩

end
end PolarHeat.Dynkin
