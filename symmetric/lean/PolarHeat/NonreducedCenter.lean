/-
The full coweight and coroot lattices coincide in the irreducible nonreduced case.
-/
import PolarHeat.OrbitDetection
import PolarHeat.FullCentralLattice
import PolarHeat.ClosedAlcove

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable [Fintype ι]

/-- A doubled root leaves no room for a proper central quotient. -/
theorem nonreduced [FiniteDimensional ℝ V] (f : Dynkin.System R)
    (ha : a ∈ roots R) (hd : (2:ℝ) • a ∈ roots R) :
    coweights R = corootSpan R := by
  have lo := (central f.toArrangement).lower
  haveI := discrete_full f.full lo
  refine le_antisymm (fun x hx => ?_) lo
  obtain ⟨z,hz⟩ := exists_nearest (corootSpan R) x
  have hm := (coweights R).sub_mem hx (lo hz.1)
  have h (g : group R) : ⟪g.val (x-z),a⟫ = 0 := by
    have hu := (cell f.toArrangement).mp (stable g (simply f.toArrangement) hz.translate)
    have ht := group.period g (central f.toArrangement) hm
    have hp := hu _ hd
    have hn := hu _ (Dynkin.neg hd)
    rw [inner_neg_right] at hn
    rw [real_inner_smul_right] at hp hn
    have he : ∃ n : ℤ, ⟪g.val (x-z),a⟫ = n := by
      obtain ⟨i,rfl|rfl⟩ := ha
      · exact ht i
      obtain ⟨n,hh⟩ := ht i
      exact ⟨-n,by rw [inner_neg_right,hh,Int.cast_neg]⟩
    obtain ⟨n,he⟩ := he
    rw [he] at hp hn ⊢
    have hu : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    have hl : -1 < n := by exact_mod_cast (show -1 < (n:ℝ) by linarith)
    rw [show n = 0 by omega,Int.cast_zero]
  suffices x-z = 0 by exact (sub_eq_zero.mp this).symm ▸ hz.1
  obtain ⟨i,rfl|rfl⟩ := ha
  · exact orbit_detects f h
  exact orbit_detects f (i := i) fun g => by simpa using h g

end Alcove

end
end PolarHeat.Harmonic
