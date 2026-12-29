/-
The 2/3, 1/3, 1/3 test point is an interior contact in the full period lattice.
-/
import PolarHeat.SphereTriple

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
lemma Lock.unique (h : Lock R L i j) (p : Periods R L Q) (hz : z ∈ L)
    (he : ⟪(R i).a,z⟫ = 1) (hs : ‖z‖ ^ 2 = 2 * ‖axis R i‖ ^ 2)
    (hu : 0 < ⟪axis R j,z⟫) : z = axis R i + axis R j := by
  obtain ⟨n,hn⟩ := p.integral _ hz j
  rw [p.dot,hn] at hu
  have hp : (0:ℝ) < n := pos_of_mul_pos_right hu (p.size j).le
  have hn' : 1 ≤ n := by have : 0 < n := by exact_mod_cast hp
                         omega
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hb := le_mul_of_one_le_right (p.size j).le hv
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have ha := sq_nonneg ‖axis R i + axis R j - z‖
  rw [norm_sub_rev,norm_sub_sq_real,h.total p,hs,inner_add_left,p.dot,p.dot,hn,he,h.size p]
  rw [norm_sub_sq_real,h.total p,hs,inner_add_left,p.dot,p.dot,hn,he,h.size p] at ha
  linarith

namespace Fork

variable (h : Fork R L i j k)
include h

lemma equality (p : Periods R L Q) (hL : L = allowed R L)
    (hz : z ∈ L) (hn : z ≠ 0) (he : ‖z‖ ^ 2 ≤ 2 * ⟪tip R i j k,z⟫) :
    z = axis R i + axis R j ∨ z = axis R i + axis R k := by
  obtain ⟨hi,hs⟩ := h.tight p hL hz hn he
  by_cases hu : 0 < ⟪axis R j,z⟫
  · exact Or.inl (h.first.unique p hz hi hs hu)
  refine Or.inr (h.second.unique p hz hi hs ?_)
  simp only [tip,inner_add_left,real_inner_smul_left] at he
  rw [p.dot i,hi] at he
  linarith [p.size i]

omit [Fintype ι] in
lemma edge' (p : Periods R L Q) :
    2 * ⟪tip R i j k,axis R i + axis R k⟫ = ‖axis R i + axis R k‖ ^ 2 := by
  rw [tip,add_comm ((1/3:ℝ) • _)]
  exact h.swap.edge p

theorem triple (p : Periods R L Q) (hL : L = allowed R L) :
    Triple L (tip R i j k) (axis R i + axis R j) (axis R i + axis R k) := by
  have hc : InCell L (tip R i j k) := by
    apply cell_iff.mpr
    intro y hy
    by_cases hn : y = 0
    · simp [hn]
    by_contra! he
    rcases h.equality p hL hy hn he.le with e|e
    · exact he.ne' (e.symm ▸ h.edge p)
    exact he.ne' (e.symm ▸ h.edge' p)
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,?_,1/3,1/3,by norm_num,by norm_num,by norm_num,rfl⟩
  · have hp := h.first.total p
    rw [e,norm_zero] at hp
    linarith [p.size i]
  · have hp := h.second.total p
    rw [e,norm_zero] at hp
    linarith [p.size i]
  · have ho := axes_orth h.first.right h.diff.symm
    rw [add_left_cancel e,real_inner_self_eq_norm_sq] at ho
    exact (p.size k).ne' ho
  intro w
  constructor
  · intro hw
    rcases eq_or_ne w 0 with rfl|hn
    · exact Or.inl rfl
    exact Or.inr (h.equality p hL hw.1 hn ((hc.nearest_iff hw.1).mp hw).ge)
  rintro (rfl|rfl|rfl)
  · exact hc
  · exact (hc.nearest_iff h.first.flip).mpr (h.edge p)
  exact (hc.nearest_iff h.second.flip).mpr (h.edge' p)

end Fork
end
end PolarHeat.Deck
