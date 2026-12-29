/-
Real and integral bases for the order-two quotient of A₃.
-/
import PolarHeat.EvenA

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

variable {b : Fin 4 → V}


def axes (b : Fin 4 → V) := ![b 0+b 1,b 0+b 2,b 0+b 3]

lemma Frame.four (h : Frame r b) : b 0+b 1+b 2+b 3 = 0 := by
  simpa [vertex, Fin.sum_univ_succ, ← add_assoc] using h.all

lemma Frame.twice (h : Frame r b) : (2:ℤ) • b 0 =
    axes b 0 + axes b 1 + axes b 2 := by
  change _ = (b 0+b 1)+(b 0+b 2)+(b 0+b 3)
  rw [two_smul]
  rw [← sub_eq_zero,show b 0 + b 0 - ((b 0+b 1)+(b 0+b 2)+(b 0+b 3)) =
    -(b 0+b 1+b 2+b 3) by abel,h.four,neg_zero]

lemma Frame.pair_cube (h : Frame r b) : pairs b 0 = cube (axes b) := by
  let L := cube (axes b)
  have ha (i) : axes b i ∈ L := Submodule.subset_span ⟨i,rfl⟩
  have he : (2:ℤ) • b 0 ∈ L := by rw [h.twice];exact L.add_mem (L.add_mem (ha 0) (ha 1)) (ha 2)
  have hj (j) : b j - b 0 ∈ L := by
    fin_cases j
    · simp
    · convert! L.sub_mem (ha 0) he using 1
      change b 1 - _ = (b 0+b 1)-_
      rw [two_smul];abel
    · convert! L.sub_mem (ha 1) he using 1
      change b 2 - _ = (b 0+b 2)-_
      rw [two_smul];abel
    · convert! L.sub_mem (ha 2) he using 1
      change b 3 - _ = (b 0+b 3)-_
      rw [two_smul];abel
  refine le_antisymm (sup_le (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i,j,rfl⟩
    simpa using L.sub_mem (hj i) (hj j)
  rintro _ ⟨i,rfl⟩
  have ht : (2:ℤ) • b 0 ∈ pairs b 0 := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hd (j) : b 0 + b j ∈ pairs b 0 := by
    convert! (pairs b 0).sub_mem ht (Submodule.mem_sup_left (coroot b 0 j)) using 1
    rw [two_smul];abel
  fin_cases i
  · exact hd 1
  · exact hd 2
  · exact hd 3


lemma Frame.space_axes (h : Frame r b) : space (axes b) = ⊤ := by
  let W := space (axes b)
  have ht := W.add_mem (W.add_mem (space_mem (axes b) 0) (space_mem (axes b) 1))
    (space_mem (axes b) 2)
  rw [← h.twice,two_smul] at ht
  have he : b 0 ∈ W := by
    convert! W.smul_mem (1/2:ℝ) ht using 1
    module
  apply top_unique
  rw [← h.spans]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact he
  · simpa [W,axes] using W.sub_mem (space_mem (axes b) 0) he
  · simpa [W,axes] using W.sub_mem (space_mem (axes b) 1) he
  · simpa [W,axes] using W.sub_mem (space_mem (axes b) 2) he

lemma Frame.square (h : Frame r b) : Square (axes b) r := by
  have ha (i j) : ⟪axes b i, axes b j⟫ = if i = j then r else 0 := by
    have he (k : Fin 3) : axes b k = b 0 + b k.succ := by fin_cases k <;> rfl
    simp only [he,inner_add_left,inner_add_right,h.value,h.gram,Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _),Fin.succ_inj,if_true,if_false]
    split <;> norm_num <;> ring
  have hl (i) : ‖axes b i‖^2 = r := by rw [← real_inner_self_eq_norm_sq,ha,if_pos rfl]
  exact ⟨⟨fun i => by rw [hl];exact h.pos, fun i j hij => by rw [ha,if_neg hij]⟩,hl⟩
end
end PolarHeat.TypeA
