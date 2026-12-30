/-
The common tangent slope factors out of the Gaussian average.
-/
import PolarHeat.SphereThreeSlopes

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Fork

variable (h : Fork R L i j k) (p : Periods R L Q)
include h p

lemma common_slope (hL : L = allowed R L) (hc : Nearest L (tip R i j k) z) :
    ampSlope R (tip R i j k-z) (along R i j k) = (R i).m / 2 * (2*fSlope (1/3) - fSlope (2/3)) := by
  rcases ((h.triple p hL).points _).mp hc with rfl|rfl|rfl
  · rw [sub_zero];exact h.base_slope p
  · exact h.flip_slope p
  rw [← (swap_equal R i j k).1,← (swap_equal R i j k).2]
  exact h.swap.flip_slope p

theorem average_slope {S : Finset V} (hL : L = allowed R L)
    (ha : PolarHeat.Location L Q (tip R i j k) S) :
    (∑ c ∈ S, amp R (tip R i j k-c) * ampSlope R (tip R i j k-c) (along R i j k)) /
      (∑ c ∈ S, amp R (tip R i j k-c)) = (R i).m / 2 * (2*fSlope (1/3) - fSlope (2/3)) := by
  have hp : 0 < ∑ c ∈ S, amp R (tip R i j k-c) :=
    sum_pos (fun _ _ => exp_pos _) ⟨_,(ha.points _).mpr ha.cell⟩
  rw [div_eq_iff hp.ne',mul_sum]
  exact sum_congr rfl (fun c hc => by
    rw [h.common_slope p hL ((ha.points _).mp hc),mul_comm])

end Fork

end
end PolarHeat.Deck
