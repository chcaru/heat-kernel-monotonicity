/-
A component containing an isolated positive root consists of just that line.
-/
import PolarHeat.PairGenerators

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

lemma linked.refl (R : ι → Factor V) (i : ι) : linked R i i :=
  Relation.EqvGen.refl i

lemma isolated.only (h : isolated R i) {a b : ι} (e : linked R a b) : i = a ↔ i = b := by
  induction e with
  | rel a b he =>
    constructor
    · rintro rfl
      exact by_contra fun hn => he (h _ (Ne.symm hn))
    rintro rfl
    exact by_contra fun hn => he (inner_eq_zero_symm.mp (h _ (Ne.symm hn)))
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

lemma isolated.block_mem (h : isolated R i) (hz : z ∈ block R i) :
    ∃ r : ℝ, z = r • (R i).a := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    have e := (h.only hj).mp rfl
    exact ⟨1,by rw [e,one_smul]⟩
  | zero => exact ⟨0,(zero_smul ..).symm⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    exact ⟨a+b,(add_smul ..).symm⟩
  | smul a _ _ hw =>
    obtain ⟨b,rfl⟩ := hw
    exact ⟨a*b,(mul_smul ..).symm⟩

lemma Periods.restore (p : Periods R L Q) (hi : isolated R i)
    (h : single R z) (ht : touched R z i) : part R z i = z := by
  rcases h with h|⟨j,hj⟩
  · exact (ht (h i)).elim
  have hl : linked R i j := by_contra fun hn =>
    ht (block_orthogonal hn (linked.refl R i).mem hj)
  have he := (hi.only hl).mp rfl
  subst j
  obtain ⟨b,rfl⟩ := hi.block_mem hj
  rw [part,axis,real_inner_smul_right,real_inner_self_eq_norm_sq,smul_smul,
    mul_assoc,mul_inv_cancel₀ (p.pos_sq _).ne',mul_one]

lemma axis_orth (hi : isolated R i) (hji : j ≠ i) :
    ⟪(R j).a,axis R i⟫ = 0 := by
  rw [axis,real_inner_smul_right,inner_eq_zero_symm.mp (hi _ hji),mul_zero]

lemma axes_orth (hi : isolated R i) (hji : j ≠ i) :
    ⟪axis R i,axis R j⟫ = 0 := by
  simp [axis,real_inner_smul_right,real_inner_smul_left,hi _ hji]

lemma part_add (R : ι → Factor V) (i : ι) (x y : V) :
    part R (x+y) i = part R x i + part R y i := by
  rw [part,part,part,inner_add_right,add_smul]

lemma part_zero (h : ¬ touched R z i) : part R z i = 0 := by
  rw [part,not_not.mp h,zero_smul]
end
end PolarHeat.Deck
