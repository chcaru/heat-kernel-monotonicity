/-
The product and energy comparisons extend to any collection of signed columns.
-/
import ClassicalGroups.Draw

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem multiple_mono {p : Shape n} (h : Monotone p) (d : ℕ) :
    Monotone (d • p) := by
  intro i j hij
  rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h hij) (by positivity)

theorem multiple (k : Fin n) (d : ℕ) :
    d*cost k ≤ C (d • col k) ∧ D (d • col k) ≤ D (col k)^d := by
  induction d with
  | zero => simp [zero_C (Fin.pos k),zero_D]
  | succ d ih =>
    rw [succ_nsmul,pow_succ,Nat.cast_succ,add_mul,one_mul]
    have h := col_mono k
    exact ⟨(add_le_add ih.1 (energy_col k)).trans
      (C_add (Fin.pos k) (multiple_mono h _) h),
      (D_mul (multiple_mono h _) h).trans (mul_le_mul_of_nonneg_right ih.2 (nonneg_D _))⟩

theorem estimate (hn : 0 < n) (g : Counts n) :
    charge g ≤ C (draw g) ∧ D (draw g) ≤ ∏ k, D (col k)^g k := by
  have he (s : Finset (Fin n)) :
      Monotone (∑ k ∈ s, g k • col k) ∧
      ∑ k ∈ s, (g k:ℝ)*cost k ≤ C (∑ k ∈ s, g k • col k) ∧
      D (∑ k ∈ s, g k • col k) ≤ ∏ k ∈ s, D (col k)^g k := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty,prod_empty,zero_C hn,zero_D]
      exact ⟨monotone_const,le_rfl,le_rfl⟩
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,prod_insert hi]
      have hm := multiple_mono (col_mono i) (g i)
      have hh := multiple i (g i)
      exact ⟨hm.add ih.1,(add_le_add hh.1 ih.2.1).trans (C_add hn hm ih.1),
        (D_mul hm ih.1).trans (mul_le_mul hh.2 ih.2.2 (nonneg_D _) (pow_nonneg (nonneg_D _) _))⟩
  exact (he univ).2

theorem label_charge (hn : 0 < n) (g : Counts n) :
    (boxes g:ℝ)/2*n ≤ casimir (base n + draw g) :=
  (base_charge g).trans (estimate hn g).1
end
end HeatKernel.FirstFoot.LateTime
