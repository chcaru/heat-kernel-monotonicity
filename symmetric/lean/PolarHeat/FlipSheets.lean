/-
A pair flip using a nonsplit factor does not belong to the product cover lattice.
-/
import PolarHeat.ThreeSheets
import PolarHeat.SphereContact

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

section
omit [Fintype ι]

lemma Lock.other (h : Lock R L i j) : axis R j ∉ L := by
  intro he
  exact h.missing (by simpa using L.sub_mem h.flip he)

lemma Periods.on_cover (p : Periods R L Q) (hi : isolated R i) (hz : z ∈ Q) :
    part R z i ∈ L := by
  have hp := p.cover hz
  clear hz
  induction hp using Submodule.span_induction with
  | mem x hx =>
    by_cases he : touched R x i
    · rw [p.restore hi hx.2 he]; exact hx.1
    rw [part_zero he]
    exact L.zero_mem
  | zero => simp [part]
  | add _ _ _ _ ha hb => rw [part_add]; exact L.add_mem ha hb
  | smul b x _ hh =>
    rw [← Int.cast_smul_eq_zsmul ℝ,part,real_inner_smul_right,← smul_smul,
      Int.cast_smul_eq_zsmul]
    exact L.smul_mem b hh

lemma Periods.excluded (p : Periods R L Q) (hi : isolated R i) (hn : axis R i ∉ L)
    (he : ⟪(R i).a,z⟫ = 1) : z ∉ Q := by
  intro hz
  have h := p.on_cover hi hz
  rw [part,he,one_smul] at h
  exact hn h

lemma Lock.separate (h : Lock R L i j) (p : Periods R L Q) :
    axis R i + axis R j ∉ Q := by
  apply p.excluded h.left h.missing
  rw [inner_add_right,p.eval,axis_orth h.right h.ne,add_zero]

end

theorem Fork.location [DecidableEq V] (h : Fork R L i j k) (p : Periods R L Q)
    (hL : L = allowed R L) :
    Location L Q (tip R i j k) {0,axis R i + axis R j,axis R i + axis R k} := by
  apply (h.triple p hL).location (h.first.separate p) (h.second.separate p)
  apply p.excluded h.first.right h.first.other
  rw [add_sub_add_left_eq_sub,inner_sub_right,p.eval,axis_orth h.second.right h.diff,sub_zero]
end
end PolarHeat.Deck
