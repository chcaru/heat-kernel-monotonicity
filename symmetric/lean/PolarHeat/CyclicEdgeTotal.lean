/-
Sum an arbitrary odd angular test on the type A edge.
-/
import PolarHeat.TypeASlope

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

variable {a b d k' : ℕ} {l : ℤ}

def testAt (F : ℝ → ℝ) (x v u : V) := F ⟪u,x⟫ * ⟪u,v⟫

lemma Frame.test_value (h : Frame r e) (hij : i ≠ j) {F : ℝ → ℝ} (hF : Function.Odd F) :
    let u := 1/((n:ℝ)-1)
    ∑ k, testAt F (point e i j) (direction e j) (root r e k j) =
      n * (((n:ℝ)-2) * F u - F (1-u)) := by
  let g (k) := testAt F (point e i j) (direction e j) (root r e k j)
  let u := 1/((n:ℝ)-1)
  have hj : g j = 0 := by simp [g,root,rescale,testAt]
  have ht (k) (hk : k ≠ j) :
      g k = F (u-(if k = i then 1 else 0)) * n := by
    simp only [g,testAt,point,direction,inner_sub_right,inner_neg_right,real_inner_smul_right,
      h.root_value,if_neg hk,if_neg (Ne.symm hij),if_true]
    unfold u
    congr 2 <;> ring
  have hi : g i = -F (1-u) * n := by
    rw [ht i hij,if_pos rfl,← neg_sub 1 u,hF]
  have hx (k) (hk : k ∈ (univ.erase j).erase i) : g k = F u * n := by
    rw [ht k (mem_erase.mp (mem_erase.mp hk).2).1,if_neg (mem_erase.mp hk).1,sub_zero]
  have hm : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
  change ∑ k, g k = _
  rw [← sum_erase_add univ g (mem_univ j),hj,add_zero,← sum_erase_add _ g hm,hi,
    sum_congr rfl hx,sum_const,nsmul_eq_mul,card_erase_of_mem hm,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin, Nat.cast_sub (by have := h.rank;omega),
    Nat.cast_sub (by have := h.rank;omega),Nat.cast_one,sub_sub,one_add_one_eq_two]
  ring

end
end PolarHeat.TypeA
