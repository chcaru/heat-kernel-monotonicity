/-
A calculation in the three orthogonal directions. The other roots make zero contribution.
-/
import PolarHeat.FlipSheets
import PolarHeat.ThirdSlope

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Fork

variable (h : Fork R L i j k) (p : Periods R L Q)
include h p

omit [Fintype ι] in
lemma derivatives :
    ⟪(R i).a,along R i j k⟫ = -1 ∧
    ⟪(R j).a,along R i j k⟫ = 1 ∧ ⟪(R k).a,along R i j k⟫ = 1 := by
  simp only [along,inner_add_right,inner_neg_right,p.eval,axis_orth h.first.left h.first.ne.symm,
    axis_orth h.first.left h.second.ne.symm,axis_orth h.first.right h.first.ne,
    axis_orth h.first.right h.diff.symm,axis_orth h.second.right h.second.ne,
    axis_orth h.second.right h.diff]
  norm_num

omit [Fintype ι] in
lemma phases :
    ⟪(R i).a,tip R i j k⟫ = 2/3 ∧
    ⟪(R j).a,tip R i j k⟫ = 1/3 ∧ ⟪(R k).a,tip R i j k⟫ = 1/3 := by
  simp only [tip,inner_add_right,real_inner_smul_right,p.eval,axis_orth h.first.left h.first.ne.symm,
    axis_orth h.first.left h.second.ne.symm,axis_orth h.first.right h.first.ne,
    axis_orth h.first.right h.diff.symm,axis_orth h.second.right h.second.ne,
    axis_orth h.second.right h.diff]
  norm_num

omit p [Fintype ι] in
lemma other {l : ι} (hi : l ≠ i) (hj : l ≠ j) (hk : l ≠ k) : ⟪(R l).a,along R i j k⟫ = 0 := by
  simp [along,inner_add_right,axis_orth h.first.left hi,axis_orth h.first.right hj,
    axis_orth h.second.right hk]

lemma three_sum (f : ι → ℝ) :
    (∑ l, f l * ⟪(R l).a,along R i j k⟫) = -f i + f j + f k := by
  classical
  rw [← sum_subset (subset_univ {i,j,k})]
  · have h₁ := h.derivatives p
    simp [h.first.ne,h.second.ne,h.diff,h₁.1,h₁.2.1,h₁.2.2,add_assoc]
  intro l _ hl
  simp only [mem_insert,mem_singleton,not_or] at hl
  rw [h.other hl.1 hl.2.1 hl.2.2,mul_zero]

lemma slope (x : V) :
    ampSlope R x (along R i j k) = (R i).m / 2 *
    (-fSlope ⟪(R i).a,x⟫ + fSlope ⟪(R j).a,x⟫ + fSlope ⟪(R k).a,x⟫) := by
  rw [ampSlope,h.three_sum p (fun l => (R l).m / 2 * fSlope ⟪(R l).a,x⟫),
    ← h.first.multiplicity,← h.second.multiplicity]
  ring

end Fork
end
end PolarHeat.Deck
