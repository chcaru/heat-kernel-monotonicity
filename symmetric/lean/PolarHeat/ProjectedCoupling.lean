/-
Sharp projection bound and equality at an isolated root only.
-/
import PolarHeat.LongestWall
import PolarHeat.Projection

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

variable [FiniteDimensional ℝ V]

theorem component_identity (p : Periods R L Q) (z : V) (i : ι) :
    ‖(block R i).starProjection z - part R z i‖ ^ 2 =
      ‖(block R i).starProjection z‖ ^ 2 - ‖part R z i‖ ^ 2 := by
  have hm : part R z i ∈ block R i := (block R i).smul_mem _
    ((block R i).smul_mem _ (linked.refl R i).mem)
  rw [norm_sub_sq_real,real_inner_comm,inner_project hm,p.perpendicular]
  ring

theorem projected_long (p : Periods R L Q) (hc : CentralValues R z)
    (hi : touched R z i) (hl : ∀ j, linked R i j → ‖(R j).a‖ ≤ ‖(R i).a‖) :
    (‖(R i).a‖ ^ 2)⁻¹ ≤ ‖(block R i).starProjection z‖ ^ 2 ∧
    ((‖(R i).a‖ ^ 2)⁻¹ = ‖(block R i).starProjection z‖ ^ 2 → isolated R i) := by
  let B := block R i
  let y := B.starProjection z
  rw [← p.length,← hi.length hc]
  refine ⟨sub_nonneg.mp (by rw [← component_identity p]; exact sq_nonneg _),fun he j hj => ?_⟩
  have hy : y = part R z i := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((component_identity p z i).trans (sub_eq_zero.mpr he.symm))))
  have hm : Longest R y i := by
    refine ⟨?_,fun a b hb hba => ?_⟩
    · rw [touched,hy,p.on_axis]; exact hi
    apply hl
    apply linked.join _ hba
    by_contra h
    exact hb (by rw [hy,part_disjoint (fun e => h e.rev)])
  by_contra hn
  have hh : linked R i j := Relation.EqvGen.rel _ _ hn
  have ha := hm.axis_lt p hj
  have hz : ⟪(R j).a,z⟫ = ⟪(R j).a,part R z i⟫ := (inner_project hh.mem z).symm.trans
    (congrArg (fun b => ⟪(R j).a,b⟫) hy)
  have hs : |⟪(R j).a,z⟫| < 1 := by
    rw [hz]
    rcases hi.value hc with e|e <;> simpa [e] using ha
  have hzero : ⟪(R j).a,z⟫ = 0 := by
    rcases hc j with e|e|e
    · exact e
    all_goals norm_num [e] at hs
  rw [hz,part,axis,real_inner_smul_right,real_inner_smul_right,real_inner_comm (R i).a (R j).a] at hzero
  exact mul_ne_zero hi (mul_ne_zero (inv_ne_zero (p.pos_sq i).ne') hn) hzero

end
end PolarHeat.Deck
