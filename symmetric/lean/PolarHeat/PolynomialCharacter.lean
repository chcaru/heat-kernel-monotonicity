/-
Every lower orbit in a monic polynomial has the same coweight character as its leading term.
-/
import PolarHeat.CoweightCharacter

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

variable {A : Functional V}

theorem Polynomial.character (h : Polynomial R L q u A) (p : CentralForm R L)
    (f : Oriented R q) (hu : u ∈ Weights R L q) (hz : integerOn (rootLattice R) z) (x : V) :
    monic R u A (x+z) = monic R u A x * exponential u z := by
  obtain ⟨s,hs,c,he⟩ := h.expansion p f
  rw [he,Pi.add_apply,Pi.add_apply,Finset.sum_apply,Finset.sum_apply,add_mul,sum_mul,
    orbit_character p f hu hz]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi := hs i.property
  rw [Pi.smul_apply,Pi.smul_apply,orbit_character p f (show i.val ∈ Weights R L q from
    ⟨hi.1,hi.2.1⟩) hz,congruent_character hz (cone_root hi.2.2.1),smul_mul_assoc]

end
end PolarHeat.Harmonic
