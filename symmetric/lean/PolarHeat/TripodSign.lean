/-
A strictly negative amplitude derivative on all three regular lifts.
-/
import PolarHeat.TripodSlope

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

omit [Fintype ι] in
lemma orientation : ⟪tip R i j k,along R i j k⟫ = 0 := by
  have he := h.phases p
  rw [along,inner_add_right,inner_add_right,inner_neg_right,real_inner_comm (axis R i),
    real_inner_comm (axis R j),real_inner_comm (axis R k),p.dot,p.dot,p.dot,
    he.1,he.2.1,he.2.2,← h.first.size p,← h.second.size p]
  ring

omit [Fintype ι] in
lemma tangent : ⟪tip R i j k - (axis R i + axis R j),along R i j k⟫ = 0 := by
  have he := h.derivatives p
  rw [inner_sub_left,h.orientation p,inner_add_left,p.dot,p.dot,he.1,he.2.1,← h.first.size p]
  ring

lemma direction : ampSlope R (tip R i j k) (along R i j k) < 0 := by
  have he := h.phases p
  rw [h.slope p,he.1,he.2.1,he.2.2]
  exact mul_neg_of_pos_of_neg (half_pos (p.pos _)) (by linarith [third_sign])

lemma opposite : ampSlope R (tip R i j k - (axis R i + axis R j)) (along R i j k) < 0 := by
  have he := h.phases p
  rw [h.slope p]
  simp only [inner_sub_right,inner_add_right,p.eval,he.1,he.2.1,he.2.2,
    axis_orth h.first.left h.first.ne.symm,axis_orth h.first.left h.second.ne.symm,
    axis_orth h.first.right h.first.ne,axis_orth h.first.right h.diff.symm,add_zero,
    zero_add,sub_zero,show (2:ℝ)/3 - 1 = -(1/3) by norm_num,
    show (1:ℝ)/3 - 1 = -(2/3) by norm_num,fSlope_neg]
  exact mul_neg_of_pos_of_neg (half_pos (p.pos _)) (by linarith [third_sign])

omit h p [Fintype ι] in
lemma swap_equal (R : ι → Factor V) (i j k : ι) :
    tip R i k j = tip R i j k ∧ along R i k j = along R i j k :=
  ⟨add_comm ..,add_right_comm ..⟩

lemma all_three {c : V} (hL : L = allowed R L) (hc : Nearest L (tip R i j k) c) :
    ⟪tip R i j k-c,along R i j k⟫ = 0 ∧ ampSlope R (tip R i j k-c) (along R i j k) < 0 := by
  rcases ((h.triple p hL).points _).mp hc with rfl|rfl|rfl
  · rw [sub_zero]; exact ⟨h.orientation p,h.direction p⟩
  · exact ⟨h.tangent p,h.opposite p⟩
  rw [← (swap_equal R i j k).1,← (swap_equal R i j k).2]
  exact ⟨h.swap.tangent p,h.swap.opposite p⟩

end Fork
end
end PolarHeat.Deck
