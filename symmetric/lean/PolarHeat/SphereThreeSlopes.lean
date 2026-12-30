/-
The three individual logarithmic amplitudes have the same derivative.
-/
import PolarHeat.TripodSign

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

lemma base_slope :
    ampSlope R (tip R i j k) (along R i j k) = (R i).m / 2 * (2*fSlope (1/3) - fSlope (2/3)) := by
  have he := h.phases p
  rw [h.slope p,he.1,he.2.1,he.2.2]
  ring

lemma flip_slope :
    ampSlope R (tip R i j k - (axis R i + axis R j)) (along R i j k) =
      (R i).m / 2 * (2*fSlope (1/3) - fSlope (2/3)) := by
  have he := h.phases p
  rw [h.slope p]
  simp only [inner_sub_right,inner_add_right,p.eval,he.1,he.2.1,he.2.2,
    axis_orth h.first.left h.first.ne.symm,axis_orth h.first.left h.second.ne.symm,
    axis_orth h.first.right h.first.ne,axis_orth h.first.right h.diff.symm,add_zero,
    zero_add,sub_zero,show (2:ℝ)/3 - 1 = -(1/3) by norm_num,
    show (1:ℝ)/3 - 1 = -(2/3) by norm_num,fSlope_neg]
  ring

end Fork

end
end PolarHeat.Deck
