/-
The long root meeting a half period in type C.
-/
import PolarHeat.SignedFullSpan
import PolarHeat.CentralCutLength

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

lemma Family.double_touched (h : Family r s l m f R) (hs : Simple R)
    (hl : 0 < l) (hz : Spin r f z) :
    ∃ i, touched R z i ∧ 2*‖Deck.part R z i‖^2 = r/2 := by
  obtain ⟨u,hu,hu',hu''⟩ := h.signed hz 0
  have hw := ((h.check hs (witness_test R)).mp (all_witness R)).2.1 hl 0
  refine rootWitness.doubled h.positive ?_ hu'' hu'
  rcases hu with rfl | rfl
  · exact hw
  rw [rescale,smul_neg,smul_neg,(witness_test R).symm]
  exact hw

end
end PolarHeat.ClassicalType
