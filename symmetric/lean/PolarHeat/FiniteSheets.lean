/-
Short central representatives determine their cosets by ternary labels, giving a finite transversal including zero.
-/
import PolarHeat.CompactPeriods

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}


omit [Fintype ι] in
lemma encode (h : CentralValues R z) : ∃ b : ι → Fin 3, ∀ i, ⟪(R i).a,z⟫ = ![0,1,-1] (b i) := by
  have he (i) : ∃ j : Fin 3,⟪(R i).a,z⟫ = ![0,1,-1] j := by
    rcases h i with hi|hi|hi
    · exact ⟨0,hi⟩
    · exact ⟨1,hi⟩
    exact ⟨2,hi⟩
  exact Classical.axiomOfChoice he

theorem sheets [FiniteDimensional ℝ V] [DiscreteTopology L] (h : CentralForm R L) :
    ∃ (τ : Type) (_ : Fintype τ) (W : τ → V), Transversal L (compactPeriods R L) W ∧
      (∃ i,W i = 0) ∧ ∀ i, InCell (compactPeriods R L) (W i) := by
  classical
  let Q := compactPeriods R L
  have p : Periods R L Q := periods_compact h
  haveI := discrete_subgroup p.sub
  let I := proj Q '' (L : Set V)
  let W := fun i : I => lift Q i.val
  have he (i : I) : proj Q (W i) = i.val := (short_lift _).choose_spec.1
  have hi (i : I) : InCell Q (W i) := (short_lift _).choose_spec.2
  have hw (i : I) : W i ∈ L := by
    obtain ⟨x,hx,h⟩ := i.property
    have hz := p.sub (proj_eq.mp (h.trans (he i).symm))
    simpa using L.add_mem hz hx
  have tr : Transversal L Q W := by
    refine ⟨p.sub,hw,fun z hz => ?_,fun i j e => ?_⟩
    · exact ⟨⟨proj Q z,z,hz,rfl⟩,proj_eq.mp (he _)⟩
    exact Subtype.ext (by rw [← he,← he]; exact (proj_eq.mpr e).symm)
  choose label lab using fun i => encode (cell_labels p (hw i) (hi i))
  have inj : Function.Injective label := by
    intro i j hij
    apply tr.unique
    apply Submodule.mem_sup_right
    refine ⟨L.sub_mem (hw i) (hw j),euclidean.mem (R := R) ?_⟩
    intro k
    rw [inner_sub_right,lab,lab,hij,sub_self]
  refine ⟨I,Fintype.ofInjective _ inj,W,tr,?_,hi⟩
  let i : I := ⟨proj Q 0,0,L.zero_mem,rfl⟩
  refine ⟨i,norm_eq_zero.mp ?_⟩
  rw [← cell_dist.mp (hi i),he]
  change ‖proj Q 0‖ = 0
  simp
end
end PolarHeat.Deck
