/-
Both the identity and the simultaneous antipode give upper bounds for the nearest distance.
-/
import PolarHeat.AxisParityCost
import PolarHeat.Nearest

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

namespace Deck

open PDE
variable {ι : Type} {R : ι → Factor V} {Q : Submodule ℤ V} {i j : ι}
    (p : Periods R L Q) (h : Lock R L i j)

include p h

omit p in
theorem Lock.different : ¬linked R i j := fun e => h.ne ((h.left.only e).mp rfl)

omit p in
theorem Lock.norm (hx : x ∈ block R i) (hy : y ∈ block R j) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real,block_orthogonal h.different hx hy]
  ring

theorem Lock.upper (hx : x ∈ block R i) (hy : y ∈ block R j)
    (hx' : ‖x‖ ≤ ‖axis R i‖) (hy' : ‖y‖ ≤ ‖axis R j‖)
    {z : V} (hz : Nearest L (x+y) z) :
    ‖x+y-z‖^2 ≤ min (‖x‖^2+‖y‖^2)
      ((‖axis R i‖-‖x‖)^2+(‖axis R j‖-‖y‖)^2) := by
  refine le_min ?_ ?_
  · rw [← h.norm hx hy, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simpa using hz.2 _ L.zero_mem
  obtain ⟨a,ha,he⟩ := endpoint_sign p h.left hx hx'
  obtain ⟨b,hb,hf⟩ := endpoint_sign p h.right hy hy'
  have hm : a+b ∈ L := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact h.flip
    · simpa [sub_eq_add_neg] using h.second p
    · simpa [sub_eq_add_neg,add_comm] using L.neg_mem (h.second p)
    · simpa [add_comm] using L.neg_mem h.flip
  have ha' : a ∈ block R i := by
    have hh : axis R i ∈ block R i := (block R i).smul_mem _ (linked.refl _ _).mem
    rcases ha with rfl|rfl
    · exact hh
    exact (block R i).neg_mem hh
  have hb' : b ∈ block R j := by
    have hh : axis R j ∈ block R j := (block R j).smul_mem _ (linked.refl _ _).mem
    rcases hb with rfl|rfl
    · exact hh
    exact (block R j).neg_mem hh
  have hi := pow_le_pow_left₀ (norm_nonneg _) (hz.2 _ hm) 2
  rwa [add_sub_add_comm,h.norm ((block R i).sub_mem hx ha') ((block R j).sub_mem hy hb'),
    he,hf] at hi

end Deck
end
end PolarHeat
