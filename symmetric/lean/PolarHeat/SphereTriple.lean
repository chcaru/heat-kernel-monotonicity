/-
The three active lifts of two overlapping, nonsplit pair flips.
-/
import PolarHeat.SphereMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

structure Lock (R : ι → Factor V) (L : Submodule ℤ V) (i j : ι) : Prop
    extends Match R i j where
  flip : axis R i + axis R j ∈ L
  missing : axis R i ∉ L

structure Fork (R : ι → Factor V) (L : Submodule ℤ V) (i j k : ι) : Prop where
  first : Lock R L i j
  second : Lock R L i k
  diff : j ≠ k

def tip (R : ι → Factor V) (i j k : ι) :=
  (1/3 : ℝ) • (axis R i + axis R j) + (1/3 : ℝ) • (axis R i + axis R k)

def along (R : ι → Factor V) (i j k : ι) :=
  -axis R i + axis R j + axis R k

omit [Fintype ι] in
lemma Lock.size (h : Lock R L i j) (p : Periods R L Q) :
    ‖axis R i‖ ^ 2 = ‖axis R j‖ ^ 2 := by
  rw [p.length,p.length,h.length]

omit [Fintype ι] in
lemma Lock.inner (h : Lock R L i j) : ⟪axis R i,axis R j⟫ = 0 :=
  axes_orth h.left h.ne.symm

omit [Fintype ι] in
lemma Lock.total (h : Lock R L i j) (p : Periods R L Q) :
    ‖axis R i + axis R j‖ ^ 2 = 2 * ‖axis R i‖ ^ 2 := by
  rw [norm_add_sq_real,h.inner,← h.size p]
  ring

namespace Fork

variable (h : Fork R L i j k)
include h

omit [Fintype ι] in
lemma swap : Fork R L i k j := ⟨h.second,h.first,h.diff.symm⟩

omit [Fintype ι] in
lemma edge (p : Periods R L Q) :
    2 * ⟪tip R i j k,axis R i + axis R j⟫ = ‖axis R i + axis R j‖ ^ 2 := by
  have he := axes_orth h.second.right h.diff
  rw [tip,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    h.first.total p,inner_add_left,inner_add_right,inner_add_right,h.first.inner,
    inner_eq_zero_symm.mp h.second.inner, he,real_inner_self_eq_norm_sq]
  ring

theorem tight (p : Periods R L Q) (hL : L = allowed R L)
    (hz : z ∈ L) (hn : z ≠ 0) (he : ‖z‖ ^ 2 ≤ 2 * ⟪tip R i j k,z⟫) :
    ⟪(R i).a,z⟫ = 1 ∧ ‖z‖ ^ 2 = 2 * ‖axis R i‖ ^ 2 := by
  have hs := p.three z h.first.left h.first.right h.first.ne.symm
    h.second.ne.symm h.diff.symm
  simp only [tip,inner_add_left,real_inner_smul_left] at he
  have ha := p.bound j hz
  have hb := p.bound k hz
  have hi : ⟪(R i).a,z⟫ = 1 := by
    by_contra hh
    linarith [p.stronger i hz hh,pow_pos (norm_pos_iff.mpr hn) 2]
  have hm := p.sphere_min hL h.first.left h.first.missing hz hi
  rw [p.dot i,hi,mul_one] at he
  rw [part,hi,one_smul] at hs
  exact ⟨hi,by linarith⟩

end Fork
end
end PolarHeat.Deck
