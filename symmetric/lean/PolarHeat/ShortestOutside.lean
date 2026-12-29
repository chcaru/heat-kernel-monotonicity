/-
A shortest period outside a subgroup and its midpoint. Distances
to all lattice points are compared, including ties.
-/
import PolarHeat.OrthogonalSplit
import PolarHeat.Discrete

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

structure Outside (L H : Submodule ℤ V) (z : V) : Prop where
  sub : H ≤ L
  mem : z ∈ L
  away : z ∉ H
  minimal : ∀ w ∈ L, w ∉ H → ‖z‖ ^ 2 ≤ ‖w‖ ^ 2

lemma outside_exists [FiniteDimensional ℝ V] [DiscreteTopology L] (hle : H ≤ L) (h : ¬L ≤ H) :
    ∃ z, Outside L H z := by
  obtain ⟨z,hz,hn,hm⟩ := shortest_complement h
  exact ⟨z,hle,hz,hn,hm⟩

namespace Outside

omit [InnerProductSpace ℝ V] in
lemma nonzero (h : Outside L H z) : z ≠ 0 := fun e => h.away (e ▸ H.zero_mem)

lemma bound (h : Outside L H z) (hw : w ∈ H) : 2 * ⟪z,w⟫ ≤ ‖w‖ ^ 2 :=
  min_inner_bound (h.minimal _ (L.sub_mem h.mem (h.sub hw)) (sub_outside h.away hw))

lemma less (h : Outside L H z) (hw : w ∈ L) (h0 : w ≠ 0) (hne : w ≠ z) :
    ⟪z,w⟫ < ‖w‖ ^ 2 := by
  by_cases hh : w ∈ H
  · linarith [h.bound hh, pow_pos (norm_pos_iff.mpr h0) 2]
  have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) 2
  rw [norm_sub_sq_real] at hp
  linarith [h.minimal _ hw hh]

lemma midpoint (h : Outside L H z) :
    ∀ w, Nearest L ((1/2 : ℝ) • z) w ↔ w = 0 ∨ w = z := by
  have hx : InCell L ((1/2 : ℝ) • z) := by
    apply cell_iff.mpr
    intro y hy
    rw [real_inner_smul_left]
    by_cases he : y = 0
    · simp [he]
    by_cases hz : y = z
    · rw [hz, real_inner_self_eq_norm_sq]; linarith
    linarith [h.less hy he hz]
  intro w
  constructor
  · intro hw
    by_contra! he
    have hb := (hx.nearest_iff hw.1).mp hw
    rw [real_inner_smul_left] at hb
    linarith [h.less hw.1 he.1 he.2]
  rintro (e|e) <;> subst w
  · exact hx
  rw [hx.nearest_iff h.mem, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- The reflected shortest period gives the other half of the
subgroup estimate. No enumeration of possible centers is needed. -/
lemma reflected (h : Outside L H z) (hξ : (2 : ℝ) • ξ ∈ H)
    (he : ⟪ξ,z⟫ = ‖ξ‖ ^ 2) : Outside L H ((2 : ℝ) • ξ - z) := by
  have hh : ‖(2 : ℝ) • ξ - z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg two_pos.le, real_inner_smul_left, he]
    ring
  refine ⟨h.sub, L.sub_mem (h.sub hξ) h.mem, ?_, fun w hw hn => hh.trans_le (h.minimal _ hw hn)⟩
  intro hn
  exact h.away (by simpa using H.sub_mem hξ hn)

lemma half_bound (h : Outside L H z) (hξ : (2 : ℝ) • ξ ∈ H)
    (he : ⟪ξ,z⟫ = ‖ξ‖ ^ 2) (hw : w ∈ H) : 2 * ⟪ξ,w⟫ ≤ ‖w‖ ^ 2 := by
  have hr := (h.reflected hξ he).bound hw
  rw [inner_sub_left, real_inner_smul_left] at hr
  linarith [h.bound hw]

lemma outer_bound (h : Outside L H z) (hξ : (2 : ℝ) • ξ ∈ H)
    (hw : w ∈ L) (hn : w ∉ H) :
    ‖z‖ ^ 2 - 2 * ‖ξ‖ ^ 2 ≤ ‖w‖ ^ 2 - 2 * ⟪ξ,w⟫ := by
  have hl := h.minimal _ (L.sub_mem hw (h.sub hξ)) (sub_outside hn hξ)
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg two_pos.le,
    real_inner_smul_right, real_inner_comm ξ w] at hl
  linarith [h.minimal _ hw hn]

end Outside
end
end PolarHeat
