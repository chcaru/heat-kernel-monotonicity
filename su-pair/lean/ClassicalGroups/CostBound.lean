/-
Bounding determinants by products of absolute column sums preserves the unit cost of zero lifts.
-/
import ClassicalGroups.JetMajorant

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem det_bound (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ∏ j, ∑ i, ‖A i j‖ := by
  rw [Matrix.det_apply,Fintype.prod_sum (κ := fun _ => Fin n) (fun j i => ‖A i j‖)]
  refine (norm_sum_le _ _).trans ?_
  let f : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) :=
    ⟨fun σ => σ,fun _ _ h => Equiv.ext (congrFun h)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map f))
    (fun i _ _ => by positivity))
  rw [sum_map]
  apply sum_le_sum
  intro σ _
  rw [norm_units_zsmul,norm_prod]
  exact le_rfl

theorem col_bound {q : ℕ} (hq : q ≤ 2*n) {k : ℤ} (ht : 0 < T)
    (hn : 1024*n ≤ T) (hz : ‖z‖ ≤ 2*T) :
    ∑ i : Fin n, ‖B q (consecutive n i) (k:ℂ) z‖ ≤ exp (T/8*(k:ℝ)^2) := by
  by_cases hk : k = 0
  · simp only [hk,Int.cast_zero,B_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero]
    by_cases h : ∃ i : Fin n, consecutive n i = q
    · obtain ⟨j,rfl⟩ := h
      simp [index_inj.eq_iff,apply_ite]
    push Not at h
    simp [h]
  have hh := int_one hk
  refine le_trans (sum_le_card_nsmul _ _ (exp ((16*n+T/16)*(k:ℝ)^2)) ?_) ?_
  · intro i _
    refine (B_bound hk ht hz).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_
      (sq_nonneg _)))
    have hi : (consecutive n i:ℝ) ≤ n := by exact_mod_cast (index_lt i).le
    have hq' : (q:ℝ) ≤ 2*n := by exact_mod_cast hq
    linarith
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (le_trans (by linarith)
    (add_one_le_exp n)) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (k:ℝ))]

theorem jets_bound (v : Fin n → ℤ) (ht : 0 < T) (hn : 1024*n ≤ T) (hz : ‖z‖ ≤ 2*T) :
    ‖(jets v z).det‖ ≤ exp (T/8*cost v) := by
  rw [cost,mul_sum,exp_sum]
  refine (det_bound _).trans (prod_le_prod (fun i _ => by positivity) (fun i _ => ?_))
  exact col_bound (show consecutive n i ≤ 2*n by have := index_lt i;omega) ht hn hz
end
end HeatKernel.FirstFoot.ShortTime
