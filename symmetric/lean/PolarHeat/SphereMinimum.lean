/-
Minimum norm of a translation moving a sphere when its single flip is unavailable.
-/
import PolarHeat.SphereMetric
import PolarHeat.ClusterPeriod

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

theorem Periods.sphere_min (p : Periods R L Q) (hL : L = allowed R L)
    (hi : isolated R i) (hn : axis R i ∉ L) (hz : z ∈ L) (he : ⟪(R i).a,z⟫ = 1) :
    2 * ‖axis R i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  classical
  let s := univ.filter fun j => isolated R j ∧ ‖(R i).a‖ ^ 2 = ‖(R j).a‖ ^ 2
  have hs (j : ι) : j ∈ s ↔ isolated R j ∧ ‖(R i).a‖ ^ 2 = ‖(R j).a‖ ^ 2 := by simp [s]
  have hp := p.project hL (s := s) (fun j hj => ((hs j).mp hj).1)
    (fun j k h _ => by rw [hs,hs,h.length,and_iff_right h.left,and_iff_right h.right]) hz
  have hb : part R z i = axis R i := by rw [part,he,one_smul]
  by_contra! hh
  apply hn
  rw [cluster,sum_eq_single_of_mem i ((hs i).mpr ⟨hi,rfl⟩),hb] at hp
  · exact hp
  intro j hj hj'
  apply part_zero
  intro ht
  have hm := p.pair_bound (hi j hj') z
  have hx := p.minimum hz ht
  rw [hb, p.length, ((hs j).mp hj).2, ← p.length] at hm
  rw [p.length, ((hs j).mp hj).2, ← p.length] at hh
  linarith

omit [Fintype ι] in
lemma Periods.three (p : Periods R L Q) (z : V) (hi : isolated R i) (hj : isolated R j)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    ‖part R z i‖ ^ 2 + ‖part R z j‖ ^ 2 + ‖part R z k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have he := sq_nonneg ‖part R z i + part R z j + part R z k - z‖
  rw [norm_sub_sq_real,norm_add_sq_real,norm_add_sq_real,inner_add_left,
    inner_add_left,inner_add_left,part_orthogonal (hi _ hji),part_orthogonal (hi _ hki),
    part_orthogonal (hj _ hkj),p.perpendicular,p.perpendicular,p.perpendicular] at he
  linarith
end
end PolarHeat.Deck
