/-
The six directions of A₃ in the orthogonal period basis.
-/
import PolarHeat.PairCube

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


lemma axis_pair (r : ℝ) (g : V → ℝ)
    {i j k : Fin 3} (hs : axes b i + axes b j = b 0 - b k.succ) :
    pair g (rescale r (axes b i)) (rescale r (axes b j)) =
    g (root r b i.succ j.succ) + g (root r b 0 k.succ) := by
  have he (l : Fin 3) : axes b l = b 0 + b l.succ := by fin_cases l <;> rfl
  have hd : axes b i - axes b j = b i.succ - b j.succ := by rw [he,he];abel
  rw [pair,root,root,rescale,rescale,rescale,rescale,← smul_sub,hd,← smul_add,hs]

lemma axis_mass (h : Frame r b) {g : V → ℝ} (hg : Function.Even g) :
    ∑ i, ∑ j, (if i = j then 0 else g (root r b i j)) =
      ∑ i, ∑ j, if i = j then 0 else pair g (rescale r (axes b i)) (rescale r (axes b j)) := by
  have ht (i j : Fin 4) : g (root r b j i) = g (root r b i j) := by
    rw [root,root,rescale,rescale,← neg_sub (b i) (b j),smul_neg,hg]
  have h01 := axis_pair (b := b) r g (i := 0) (j := 1) (k := 2) (by
    change (b 0+b 1)+(b 0+b 2) = b 0 - b 3
    rw [← sub_eq_zero,show (b 0+b 1)+(b 0+b 2)-(b 0-b 3) =
      b 0+b 1+b 2+b 3 by abel,h.four])
  have h02 := axis_pair (b := b) r g (i := 0) (j := 2) (k := 1) (by
    change (b 0+b 1)+(b 0+b 3) = b 0 - b 2
    rw [← sub_eq_zero,show (b 0+b 1)+(b 0+b 3)-(b 0-b 2) =
      b 0+b 1+b 2+b 3 by abel,h.four])
  have h12 := axis_pair (b := b) r g (i := 1) (j := 2) (k := 0) (by
    change (b 0+b 2)+(b 0+b 3) = b 0 - b 1
    rw [← sub_eq_zero,show (b 0+b 2)+(b 0+b 3)-(b 0-b 1) =
      b 0+b 1+b 2+b 3 by abel,h.four])
  simp (config := {decide := true}) only [Fin.sum_univ_four,Fin.sum_univ_three,if_true,if_false]
  rw [pair_swap hg (rescale r (axes b 0)) (rescale r (axes b 1)),
    pair_swap hg (rescale r (axes b 0)) (rescale r (axes b 2)),
    pair_swap hg (rescale r (axes b 1)) (rescale r (axes b 2)),h01,h02,h12]
  rw [ht 0 1,ht 0 2,ht 0 3,ht 1 2,ht 1 3,ht 2 3]
  simp only [show (0:Fin 3).succ = 1 by rfl,show (1:Fin 3).succ = 2 by rfl,
    show (2:Fin 3).succ = 3 by rfl]
  ring


lemma Data.off_diagonal (d : Data r m e R L) (hn : ∀ i,(R i).a ≠ 0)
    {g : V → ℝ} (hg : Function.Even g) :
    mass R g = m/2 * ∑ i, ∑ j, (if i = j then 0 else g (root r e i j)) := by
  classical
  let g' : V → ℝ := fun x => if x = 0 then 0 else g x
  have hg' : Function.Even g' := fun x => by simp [g',hg x]
  have he : mass R g = mass R g' :=
    sum_congr rfl fun i _ => by simp [g',hn i]
  rw [he,d.roots g' hg' (by simp [g'])]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij,root,rescale,g']
  have hne : root r e i j ≠ 0 := by
    intro hz
    have ht := d.root_value i j i
    simp [hz,Ne.symm hij] at ht
  simp [g',hij,hne]

theorem Data.positive_pair (d : Data r m b R L) (hn : ∀ i,(R i).a ≠ 0)
    (he : L = pairs b 0) : PositiveForm R L := by
  rw [he,d.pair_cube]
  refine PositiveForm.box _ r d.square d.space_axes ⟨0,0,m,le_rfl,le_rfl,d.mult.le,?_⟩
  intro g hg
  rw [zero_mul,zero_mul,zero_add,zero_add,d.off_diagonal hn hg,axis_mass d.toFrame hg]
  rfl
end
end PolarHeat.TypeA
