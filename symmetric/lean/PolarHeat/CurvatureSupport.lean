/-
The mixed Hessian obstruction rules out any residual Euclidean component.
-/
import PolarHeat.TightPair

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

def Normal (R : ι → Factor V) (z : V) : Prop :=
  ∀ v, ⟪v,z⟫ = 0 → ⟪curvature R z,v⟫ = 0

lemma Normal.parallel (h : Normal R z) (hz : z ≠ 0) :
    ∃ b : ℝ, curvature R z = b • z := by
  let b := ⟪curvature R z,z⟫ / ‖z‖ ^ 2
  have he : ⟪curvature R z - b • z,z⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)), sub_self]
  refine ⟨b,sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_)⟩
  rw [inner_sub_left,h _ he,real_inner_smul_left,inner_eq_zero_symm.mp he,mul_zero,sub_zero]

lemma Periods.positive (p : Periods R L Q) (hi : touched R z i) :
    0 < ⟪curvature R z,z⟫ := by
  rw [curvature,sum_inner]
  simp only [real_inner_smul_left,mul_assoc,← sq]
  exact sum_pos' (fun _ _ => mul_nonneg (p.pos _).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (p.pos i) (sq_pos_of_ne_zero hi)⟩

lemma Periods.support (p : Periods R L Q) (h : Normal R z) (hi : touched R z i)
    (he : ∀ j, touched R z j → linked R i j) : z ∈ block R i := by
  have hz : z ≠ 0 := fun e => hi (by rw [e,inner_zero_right])
  obtain ⟨b,hb⟩ := h.parallel hz
  have hn : b ≠ 0 := by
    intro e
    rw [e,zero_smul] at hb
    have hh := p.positive hi
    rw [hb,inner_zero_left] at hh
    exact lt_irrefl _ hh
  have hm : curvature R z ∈ block R i := by
    refine Submodule.sum_mem _ ?_
    intro j _
    by_cases hj : touched R z j
    · exact Submodule.smul_mem _ _ (he j hj).mem
    unfold touched at hj
    rw [not_not.mp hj,mul_zero,zero_smul]
    exact Submodule.zero_mem _
  simpa only [hb,inv_smul_smul₀ hn] using (block R i).smul_mem b⁻¹ hm

lemma isolated.direction (h : isolated R i) (z : V) :
    ⟪curvature R z,(R i).a⟫ = (R i).m * ‖(R i).a‖ ^ 2 * ⟪(R i).a,z⟫ := by
  rw [curvature,sum_inner,sum_eq_single i]
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; ring
  · intro j _ hj
    rw [real_inner_smul_left,inner_eq_zero_symm.mp (h _ hj),mul_zero]
  · simp

lemma isolated.rate (h : isolated R i) (hi : touched R z i) {b : ℝ}
    (hb : curvature R z = b • z) : (R i).m * ‖(R i).a‖ ^ 2 = b := by
  have e := h.direction z
  rw [hb,real_inner_smul_left,real_inner_comm (R i).a] at e
  exact mul_right_cancel₀ hi e.symm
end
end PolarHeat.Deck
