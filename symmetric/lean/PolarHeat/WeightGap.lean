/-
Sum the Jacobi factors which change under one fundamental translation.
-/
import PolarHeat.WeightLog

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


def gap (x y a : V) := logFactor ⟪a,x-y⟫ - logFactor ⟪a,x⟫

lemma gap_even (x y : V) : Function.Even (gap x y) := by
  intro a
  simp only [gap,inner_neg_left,logFactor,mul_neg,sinc_neg]

lemma gap_zero (x y : V) : gap x y 0 = 0 := by simp [gap]

lemma Frame.gap_split (h : Frame r e) (x : V) (i k l) :
    gap x (e i) (root r e k l) =
      (if k = i then gap x (e i) (root r e i l) else 0) +
      (if l = i then gap x (e i) (root r e i k) else 0) := by
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l; simp [root,rescale,gap_zero]
    simp [hl]
  by_cases hl : l = i
  · subst l
    rw [if_neg hk,if_pos rfl,zero_add,root,root,show rescale r (e k - e i) =
      -rescale r (e i - e k) by rw [rescale,rescale,← neg_sub (e i) (e k),smul_neg],gap_even x (e i)]
  simp [hk,hl,gap,inner_sub_right,h.root_value]

lemma Data.change (d : Data r m e R L) (x : V) (i) :
    2*(logAmp R (x-e i) - logAmp R x) =
    m * ∑ l, gap x (e i) (root r e i l) := by
  have he : 2*(logAmp R (x-e i) - logAmp R x) = mass R (gap x (e i)) := by
    rw [logAmp,logAmp,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun k _ => by unfold gap; ring
  rw [he,d.roots _ (gap_even x (e i)) (gap_zero x (e i))]
  rw [sum_congr rfl (fun k (_ : k ∈ univ) =>
    sum_congr rfl (fun l (_ : l ∈ univ) => d.gap_split x i k l))]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun k l => if k = i then gap x (e i) (root r e i l) else 0)]
  simp
  ring
end
end PolarHeat.TypeA
