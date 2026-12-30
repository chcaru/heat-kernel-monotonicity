/-
The two nonzero classes of changes in the gap sum.
-/
import PolarHeat.FullA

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

lemma Frame.gap_value (h : Frame r e) (hij : i ≠ j) :
    ∑ l, gap (triangle e i j) (e i) (root r e i l) =
      (logFactor (1/(n:ℝ)-1) - logFactor (1/(n:ℝ))) +
      ((n:ℝ)-2) * (logFactor ((1+1/(n:ℝ))/2-1) - logFactor ((1+1/(n:ℝ))/2)) := by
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
  change ∑ l, g l = _
  rw [← sum_erase_add univ g (mem_univ i),h0,add_zero,← sum_erase_add _ g hm,hj,
    sum_congr rfl hx,sum_const,nsmul_eq_mul,card_erase_of_mem hm,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin, Nat.cast_sub (by have := h.rank;omega),
    Nat.cast_sub (by have := h.rank;omega),Nat.cast_one,sub_sub,one_add_one_eq_two,add_comm]

end
end PolarHeat.TypeA
