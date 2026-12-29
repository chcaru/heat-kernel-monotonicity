/-
The two cosines on a locked block are always equal signs and the negative sign occurs.
-/
import PolarHeat.DiagonalPair
import PolarHeat.Simultaneous

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}


omit [Fintype ι]

lemma cos_sign (n : ℤ) : cos ((n:ℝ)*π) = 1 ∨ cos ((n:ℝ)*π) = -1 := by
  have h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  have e := cos_add_int_mul_two_pi 0 (n/2)
  rw [zero_add,cos_zero] at e
  rcases h with h|h
  · left
    convert e using 2
    conv_lhs => rw [h]
    push_cast;ring
  right
  rw [show (n:ℝ)*π = ((↑(n/2:ℤ):ℝ) * (2 * π)) + π by
    conv_lhs => rw [h]
    push_cast;ring,cos_add_pi,e]

lemma Lock.signs (h : Lock R L i j) (p : Periods R L Q) (hz : z ∈ diagonal R i j) :
    cos (⟪(R i).a,z⟫*π) = cos (⟪(R j).a,z⟫*π) ∧
    (cos (⟪(R i).a,z⟫*π) = 1 ∨ cos (⟪(R i).a,z⟫*π) = -1) := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  simp only [← Int.cast_smul_eq_zsmul ℝ,inner_add_right,inner_sub_right,real_inner_smul_right,
    p.eval,axis_orth h.left h.ne.symm,axis_orth h.right h.ne]
  constructor
  · convert (cos_sub_int_mul_two_pi (((a:ℝ)+b)*π) b).symm using 2 <;> ring
  convert cos_sign (a+b) using 3 <;> push_cast <;> ring
end
end PolarHeat.Deck
