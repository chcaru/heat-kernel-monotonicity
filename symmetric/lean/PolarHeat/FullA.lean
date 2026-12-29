/-
Exclusion of the full weight lattice for every multiplicity and scale, and type A reduction.
-/
import PolarHeat.WeightGap
import PolarHeat.PairRoots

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


lemma Frame.gain (h : Frame r e) (hij : i ≠ j) :
    0 < ∑ l, gap (triangle e i j) (e i) (root r e i l) := by
  let g (l) := gap (triangle e i j) (e i) (root r e i l)
  let a := (1+1/(n:ℝ))/2
  let p := 1/(n:ℝ)
  have h0 : g i = 0 := by simp [g,root,rescale,gap_zero]
  have hj : g j = logFactor (p-1) - logFactor p := by
    have ht : ⟪root r e i j,triangle e i j⟫ = p := by
      simp [triangle,inner_add_right,real_inner_smul_right,h.root_value,hij,Ne.symm hij,p]
      ring
    simp [g,gap,inner_sub_right,ht,h.root_value,Ne.symm hij]
  have hx (k) (hk : k ∈ (univ.erase i).erase j) :
      g k = logFactor (a-1) - logFactor a := by
    have hi := (mem_erase.mp (mem_erase.mp hk).2).1
    have h' := (mem_erase.mp hk).1
    have ht : ⟪root r e i k,triangle e i j⟫ = a := by
      simp [triangle,inner_add_right,real_inner_smul_right,h.root_value,hij,hi,h',a]
    simp [g,gap,inner_sub_right,ht,h.root_value,hi]
  have hm : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  change 0 < ∑ l, g l
  rw [← sum_erase_add univ g (mem_univ i),h0,add_zero,← sum_erase_add _ g hm,hj,
    sum_congr rfl hx,sum_const,nsmul_eq_mul,card_erase_of_mem hm,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin, Nat.cast_sub (by have := h.rank;omega),
    Nat.cast_sub (by have := h.rank;omega),Nat.cast_one,sub_sub,one_add_one_eq_two,add_comm]
  exact triangle_gain h.rank

theorem Data.not_full [FiniteDimensional ℝ V] [DiscreteTopology L]
    (d : Data r m e R L) (c : CentralTests R L (coroots e)) : L ≠ weights e := by
  intro hL
  subst L
  let i : Fin n := ⟨0,by have := d.rank;omega⟩
  let j : Fin n := ⟨1,by have := d.rank;omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hm := d.mean_bound c hij
  rw [amp,amp,exp_lt_exp] at hm
  have hp := mul_pos d.mult (d.gain hij)
  rw [← d.change] at hp
  linarith

theorem Data.reduce [FiniteDimensional ℝ V] [DiscreteTopology L] (d : Data r m e R L)
    (h : ∀ i, (R i).a ≠ 0) (c : CentralTests R L (coroots e)) :
    L = coroots e ∨ (n = 4 ∧ PositiveForm R L) := by
  rcases d.options c with he | he | ⟨rfl,i,j,-,hp⟩
  · exact .inl he
  · exact (d.not_full c he).elim
  exact .inr ⟨rfl,d.positive_pair h (even_form d.lo d.hi (d.not_full c) hp 0)⟩
end
end PolarHeat.TypeA
