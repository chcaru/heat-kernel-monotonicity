/-
Column costs at the full Casimir rate.
-/
import ClassicalGroups.ExactTransition

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

def amount (g : Counts n) := ∑ k, (g k:ℝ)*C (col k)

theorem exact_col (k : Fin n) :
    C (col k) = (k.val:ℝ)*(n-k.val)*(n+1)/n := by
  have hh : base n + col k =
      fun i => band n k.val i + if lower k then 0 else 1 := by
    ext i
    simp only [col,Pi.add_apply,ite_apply,left,right,Fin.lt_def,band,base]
    split_ifs <;> ring
  have hn := Fin.pos k
  rw [C,hh,energy_shift hn,band_energy hn k.isLt.le]

theorem bundle (k : Fin n) (d : ℕ) :
    d*C (col k) ≤ C (d • col k) ∧ D (d • col k) ≤ D (col k)^d := by
  induction d with
  | zero => simp [zero_C (Fin.pos k),zero_D]
  | succ d ih =>
    rw [succ_nsmul,pow_succ,Nat.cast_succ,add_mul,one_mul]
    have h := col_mono k
    exact ⟨(add_le_add ih.1 (le_refl _)).trans
      (C_add (Fin.pos k) (multiple_mono h _) h),
      (D_mul (multiple_mono h _) h).trans (mul_le_mul_of_nonneg_right ih.2 (nonneg_D _))⟩

theorem paid (hn : 0 < n) (g : Counts n) :
    amount g ≤ C (draw g) ∧ D (draw g) ≤ ∏ k, D (col k)^g k := by
  have he (s : Finset (Fin n)) :
      Monotone (∑ k ∈ s, g k • col k) ∧
      ∑ k ∈ s, (g k:ℝ)*C (col k) ≤ C (∑ k ∈ s, g k • col k) ∧
      D (∑ k ∈ s, g k • col k) ≤ ∏ k ∈ s, D (col k)^g k := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty,prod_empty,zero_C hn,zero_D]
      exact ⟨monotone_const,le_rfl,le_rfl⟩
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,prod_insert hi]
      have hm := multiple_mono (col_mono i) (g i)
      have hh := bundle i (g i)
      exact ⟨hm.add ih.1,(add_le_add hh.1 ih.2.1).trans (C_add hn hm ih.1),
        (D_mul hm ih.1).trans (mul_le_mul hh.2 ih.2.2 (nonneg_D _) (pow_nonneg (nonneg_D _) _))⟩
  exact (he univ).2

theorem limits (g : Counts n) :
    (boxes g:ℝ)/2*n ≤ amount g ∧ amount g ≤ n*(boxes g:ℝ) := by
  refine ⟨(base_charge g).trans (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (energy_col k) (by positivity)),?_⟩
  rw [amount,boxes,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [exact_col,← cost,price,Nat.cast_mul,mul_left_comm (n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := Fin.pos k
  rw [div_le_iff₀ (by positivity)]
  by_cases hz : hgt k = 0
  · simp [hz]
  have hh : (1:ℝ) ≤ hgt k := by exact_mod_cast (show 1 ≤ hgt k by omega)
  linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ n*hgt k by positivity),
    sq_nonneg (hgt k:ℝ)]
end
end HeatKernel.FirstFoot.LateTime.Finite
