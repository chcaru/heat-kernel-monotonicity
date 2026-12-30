/-
A pair flip interchanges the absolute angles, preserving multiplicities.
-/
import PolarHeat.SphereThreeTrack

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
theorem interchange [DecidableEq ι] (u : ℝ) (l : ι) :
    let x := forkPath R i j k u
    (R l).m = (R (Equiv.swap i j l)).m ∧
      |⟪(R l).a,x-(axis R i + axis R j)⟫| = |⟪(R (Equiv.swap i j l)).a,x⟫| := by
  intro x
  have hi : ⟪(R i).a,x⟫ = 1-u := by
    simp [x,forkPath,inner_add_right,real_inner_smul_right,p.eval,
      axis_orth h.first.right h.first.ne,axis_orth h.second.right h.second.ne]
  have hj : ⟪(R j).a,x⟫ = u := by
    simp [x,forkPath,inner_add_right,real_inner_smul_right,p.eval,
      axis_orth h.first.left h.first.ne.symm,axis_orth h.second.right h.diff]
  rw [inner_sub_right,inner_add_right]
  by_cases hl : l = i
  · subst l
    rw [Equiv.swap_apply_left,hi,hj,p.eval,axis_orth h.first.right h.first.ne,
      add_zero,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact ⟨h.first.multiplicity,rfl⟩
  by_cases hl' : l = j
  · subst l
    rw [Equiv.swap_apply_right,hi,hj,p.eval,axis_orth h.first.left h.first.ne.symm,
      zero_add,← neg_sub,abs_neg]
    exact ⟨h.first.multiplicity.symm,rfl⟩
  rw [Equiv.swap_apply_of_ne_of_ne hl hl',axis_orth h.first.left hl,
    axis_orth h.first.right hl',add_zero,sub_zero]
  exact ⟨rfl,rfl⟩

end Fork

end
end PolarHeat.Deck
