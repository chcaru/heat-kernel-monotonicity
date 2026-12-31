/-
A single inherited reflection orbit forces constant multiplicity for E₆, E₇ and E₈.
-/
import PolarHeat.ECoordinates

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace EShapes
open Exceptional

variable (h : Arrangement R) (d : Diagram ρ p)

variable (e : Pattern (roots R) ρ p)
include h d e

theorem uniform (c : ESeries m) (i : Fin m) (hx : x ∈ roots R) :
    mult R x = mult R (ρ⁻¹ • p i) := by
  obtain ⟨j,hj⟩ := (e _).mp hx
  have hi : ρ • x ∈ Exceptional.support p i := by
    rwa [c.certified.orbits.support_eq,← c.certified.orbits.support_eq p j]
  obtain ⟨l,hl,he⟩ := hi
  have hu : mult R (ρ⁻¹ • combine p l) = mult R (ρ⁻¹ • p i) := by
    clear he
    induction hl with
    | start => rw [vertex_value]
    | step hl j ih =>
      rw [← d.reflect,← reflect_axis d,← map_smul,h.invariant (e.simple j d.pos),ih]
  rwa [he,inv_smul_smul₀ d.pos.ne'] at hu

theorem restricted (c : ESeries m) : ∃ M, Exceptional.Restricted ρ M p R := by
  have hn : Nonempty (Fin m) := by cases c <;> exact ⟨0⟩
  let i : Fin m := Classical.arbitrary _
  refine ⟨_,h.toSimple,h.active.mpr (e.simple i d.pos),?_,e⟩
  intro j
  rw [← h.count j]
  exact uniform h d e c i ⟨_,Or.inl rfl⟩

end EShapes
end
end PolarHeat.Dynkin
