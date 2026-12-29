/-
Orthogonal projections to active root directions in the physical metric.
-/
import PolarHeat.IntegerRoots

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

namespace Periods

variable (p : Periods R L Q)
include p

lemma on_axis (i : ι) (z : V) : ⟪(R i).a,part R z i⟫ = ⟪(R i).a,z⟫ := by
  rw [part,real_inner_smul_right,p.eval,mul_one]

lemma nonzero (hi : touched R z i) : part R z i ≠ 0 :=
  fun h => hi (by rw [← p.on_axis i z,h,inner_zero_right])

lemma twice (hi : touched R z i) (hc : CentralValues R z) :
    (2 : ℝ) • part R z i ∈ Q := by
  rcases hi.value hc with e|e
  · rw [e]; exact p.coroot i
  rw [e,smul_neg]; exact Q.neg_mem (p.coroot i)

lemma perpendicular (z : V) (i : ι) : ⟪part R z i,z⟫ = ‖part R z i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have he := p.on_axis i z
  conv_lhs => lhs; rw [part,axis]
  conv_rhs => lhs; rw [part,axis]
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,he]

lemma cut (h : Outside L H z) (hq : Q ≤ H) (hi : touched R z i)
    (hl : 2 * ‖part R z i‖ ^ 2 < ‖z‖ ^ 2) :
    Cutting L H z (part R z i) :=
  ⟨h,hq (p.twice hi (p.central h hq)),p.perpendicular _ _,hl⟩

end Periods

lemma part_orthogonal (h : ⟪(R i).a,(R j).a⟫ = 0) (z : V) :
    ⟪part R z i,part R z j⟫ = 0 := by
  simp [part,axis,real_inner_smul_left,real_inner_smul_right,h]

lemma touched.length (hi : touched R z i) (hc : CentralValues R z) :
    ‖part R z i‖ ^ 2 = ‖axis R i‖ ^ 2 := by
  rcases hi.value hc with e|e <;> simp [e]

lemma part_disjoint (h : ¬linked R i j) (z : V) : ⟪(R i).a,part R z j⟫ = 0 := by
  simp [part,axis,real_inner_smul_right,orthogonal h]
end
end PolarHeat.Deck
