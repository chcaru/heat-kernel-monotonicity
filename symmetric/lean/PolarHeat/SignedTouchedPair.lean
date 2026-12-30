/-
The signed sum or difference meeting a spin period.
-/
import PolarHeat.SignedTouchedDouble

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open Deck

lemma Family.pair_touched (h : Family r s l m f R) (hs : Simple R)
    (hz : Spin r f z) (hij : i ≠ j) :
    ∃ k, touched R z k ∧ 2*‖Deck.part R z k‖^2 = r := by
  obtain ⟨u,hu,hu',hu''⟩ := h.signed hz i
  obtain ⟨v,hv,hv',hv''⟩ := h.signed hz j
  have ho : ⟪u,v⟫ = 0 := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [h.hf.ortho _ _ hij]
  have hw := ((h.check hs (witness_test R)).mp (all_witness R)).2.2
  refine rootWitness.middle (a := u+v) h.positive ?_
    (by rw [norm_add_sq_real,hu'',hv'',ho];ring) (by rw [inner_add_left,hu',hv'];ring)
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (hw i j hij).2
  · rw [← sub_eq_add_neg];exact (hw i j hij).1
  · rw [add_comm,← sub_eq_add_neg];exact (hw j i hij.symm).1
  rw [← neg_add,rescale,smul_neg,(witness_test R).symm]
  exact (hw i j hij).2

end
end PolarHeat.ClassicalType
