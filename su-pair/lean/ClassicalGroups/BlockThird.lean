/-
Linear term of the scalar equation after removing the trivial branch.
-/
import ClassicalGroups.StepGradient

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)}

theorem sum_head {f : Fin n → ℝ} {a : ℝ} (hi : i ∈ S)
    (ha : ∀ k ∈ S.erase i, f k = a) :
    ∑ k ∈ S, f k = f i + ((S.card:ℝ)-1)*a := by
  rw [← add_sum_erase _ _ hi,sum_congr rfl ha,sum_const,nsmul_eq_mul,card_erase_of_mem hi,
    Nat.cast_sub (card_pos.mpr ⟨_,hi⟩),Nat.cast_one]

theorem third_index (hn : 3 ≤ n) (h : i ≠ j) : ∃ k, Triple i j k := by
  have hc : ({i,j} : Finset (Fin n)).card < Fintype.card (Fin n) := by
    simp [h];omega
  obtain ⟨k,hk⟩ : ∃ k, k ∉ ({i,j} : Finset (Fin n)) := by
    by_contra! h0
    apply (not_le.mpr hc)
    rw [← card_univ]
    exact card_le_card fun k _ => h0 k
  simp at hk
  exact ⟨k,h,Ne.symm hk.2,Ne.symm hk.1⟩

namespace Family

variable (F : Family n)

theorem step_da (h : Cut S i j) (ht : Triple i j k) :
    D (step S) (F.A i j) 0 = F.da i j i + ((S.card:ℝ)-1)*F.da i j k := by
  rw [D_step]
  exact sum_head h.hi (fun _ hl => F.da_out ht (h.rest hl))

theorem slope (hn : 3 ≤ n) (h : Cut S i j) :
    ((n:ℝ)-2)*D (step S) (F.A i j) 0 = ((n:ℝ)-2*S.card)*F.da i j i := by
  obtain ⟨k,hk⟩ := third_index hn h.ne
  rw [F.step_da h hk]
  linear_combination ((S.card:ℝ)-1) * F.da_balance hk

theorem step_pos (hn : 3 ≤ n) (h : Cut S i j) (hs : 2*S.card < n)
    (ha : 0 < F.da i j i) : 0 < D (step S) (F.A i j) 0 := by
  have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hy : (2:ℝ)*S.card < n := by exact_mod_cast hs
  exact pos_of_mul_pos_right ((F.slope hn h).trans_gt (mul_pos (sub_pos.mpr hy) ha))
    (by linarith)

theorem step_flat (hn : 3 ≤ n) (h : Cut S i j) (hs : 2*S.card = n) :
    D (step S) (F.A i j) 0 = 0 := by
  have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hy : (2:ℝ)*S.card = n := by exact_mod_cast hs
  apply (mul_eq_zero.mp _).resolve_left (show (n:ℝ)-2 ≠ 0 by linarith)
  rw [F.slope hn h,hy,sub_self,zero_mul]

end Family
end
end HeatKernel.FirstFoot.Branches
