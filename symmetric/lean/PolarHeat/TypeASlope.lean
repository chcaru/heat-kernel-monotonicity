/-
Exact sign at the simply connected A foot for every n ≥ 4.
-/
import PolarHeat.WallSlope
import PolarHeat.TypeAFoot

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma star_sum (g : V → ℝ) (hg : Function.Even g)
    (hz : g 0 = 0) (j) (he : ∀ i k, i ≠ j → k ≠ j → g (root r e i k) = 0) :
    ∑ i, ∑ k, g (root r e i k) = 2 * ∑ i, g (root r e i j) := by
  have ht (i k) : g (root r e i k) =
      (if k = j then g (root r e i j) else 0) + (if i = j then g (root r e k j) else 0) := by
    by_cases hi : i = j
    · subst i
      by_cases hk : k = j
      · simp [hk,root,rescale,hz]
      rw [if_neg hk,if_pos rfl,zero_add,root,root,rescale,rescale,
        ← neg_sub (e k) (e j),smul_neg,hg]
    by_cases hk : k = j
    · simp [hk,hi]
    simp [hi,hk,he _ _ hi hk]
  rw [sum_congr rfl (fun i (_ : i ∈ univ) =>
    sum_congr rfl (fun k (_ : k ∈ univ) => ht i k))]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun i k => if i = j then g (root r e k j) else 0)]
  simp [two_mul]

lemma Frame.foot_star (h : Frame r e) (hij : i ≠ j) :
    ∑ k, slopeTest (point e i j) (direction e j) (root r e k j) < 0 := by
  let g (k) := slopeTest (point e i j) (direction e j) (root r e k j)
  let u := 1/((n:ℝ)-1)
  have hj : g j = 0 := by simp [g,root,rescale,slope_zero]
  have ht (k) (hk : k ≠ j) :
      g k = fSlope (u-(if k = i then 1 else 0)) * n := by
    simp only [g,slopeTest,point,direction,inner_sub_right,inner_neg_right,real_inner_smul_right,
      h.root_value,if_neg hk,if_neg (Ne.symm hij),if_true]
    unfold u
    congr 2 <;> ring
  have hi : g i = -fSlope (1-u) * n := by
    rw [ht i hij,if_pos rfl,← neg_sub 1 u,fSlope_neg]
  have hx (k) (hk : k ∈ (univ.erase j).erase i) : g k = fSlope u * n := by
    rw [ht k (mem_erase.mp (mem_erase.mp hk).2).1,if_neg (mem_erase.mp hk).1,sub_zero]
  have hm : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
  change ∑ k, g k < 0
  rw [← sum_erase_add univ g (mem_univ j),hj,add_zero,← sum_erase_add _ g hm,hi,
    sum_congr rfl hx,sum_const,nsmul_eq_mul,card_erase_of_mem hm,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin, Nat.cast_sub (by have := h.rank;omega),
    Nat.cast_sub (by have := h.rank;omega),Nat.cast_one,sub_sub,one_add_one_eq_two]
  unfold u
  linarith only [mul_neg_of_neg_of_pos (rank_slope h.rank) h.size]


theorem Data.foot_sign (h : Data r m e R L) (hij : i ≠ j) :
    ampSlope R (point e i j) (direction e j) < 0 := by
  have ht (k l) (hk : k ≠ j) (hl : l ≠ j) :
      slopeTest (point e i j) (direction e j) (root r e k l) = 0 := by
    simp [slopeTest,direction,real_inner_smul_right,h.root_value,hk,hl]
  apply neg_of_mul_neg_right _ two_pos.le
  rw [slope_sum,h.roots _ (slope_even _ _) (slope_zero ..),
    star_sum _ (slope_even _ _) (slope_zero ..) j ht]
  exact mul_neg_of_pos_of_neg (half_pos h.mult) (mul_neg_of_pos_of_neg two_pos (h.foot_star hij))
end
end PolarHeat.TypeA
