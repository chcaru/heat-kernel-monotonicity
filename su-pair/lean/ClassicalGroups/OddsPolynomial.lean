/-
Unnormalized coefficients of arbitrary finite Bernoulli products. The adjacent minors have the required sign.
-/
import ClassicalGroups.Travel

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def P (a : ℕ → ℝ) : ℕ → ℤ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | m+1 => fun k => P a m k + a m * P a m (k-1)

def delete (a : ℕ → ℝ) (i : ℕ) := fun j => if j = i then 0 else a j

variable {a : ℕ → ℝ} {m i : ℕ}

theorem outside (hi : m ≤ i) (a : ℕ → ℝ) : P (delete a i) m = P a m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext k
    rw [P,ih (by omega),delete,if_neg (by omega),P]

theorem split (hi : i < m) (a : ℕ → ℝ) (k : ℤ) :
    P a m k = P (delete a i) m k + a i * P (delete a i) m (k-1) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases h : i = m
    · subst i
      simp [P,outside (le_refl m),delete]
    have he : delete a i m = a m := if_neg (Ne.symm h)
    simp only [P,he]
    rw [ih (by omega) k,ih (by omega) (k-1)]
    ring

theorem delete_nonneg (h : ∀ i, 0 ≤ a i) (i j : ℕ) : 0 ≤ delete a i j := by
  unfold delete;split;exact le_rfl;exact h j

theorem P_nonneg (h : ∀ i, 0 ≤ a i) (m : ℕ) (k : ℤ) : 0 ≤ P a m k := by
  induction m generalizing k with
  | zero => simp [P];split <;> norm_num
  | succ m ih => exact add_nonneg (ih _) (mul_nonneg (h _) (ih _))

theorem P_minor (h : ∀ i, 0 ≤ a i) (m : ℕ) (j k : ℤ) (hjk : j ≤ k) :
    P a m (j-1) * P a m (k+1) ≤ P a m j * P a m k := by
  induction m generalizing j k with
  | zero =>
    simp only [P]
    split_ifs <;> first | omega | norm_num
  | succ m ih =>
    have e1 := ih j k hjk
    have e2 := mul_le_mul_of_nonneg_left (ih (j-1) k (by omega)) (h m)
    have e3 := mul_le_mul_of_nonneg_left (ih (j-1) (k-1) (by omega)) (sq_nonneg (a m))
    have e4 : P a m (j-1)*P a m k ≤ P a m j * P a m (k-1) := by
      rcases hjk.eq_or_lt with rfl|hjk
      · exact le_of_eq (mul_comm _ _)
      simpa using ih j (k-1) (by omega)
    simp only [P,add_sub_cancel_right,sub_add_cancel] at *
    linarith only [e1,e2,e3,mul_le_mul_of_nonneg_left e4 (h m)]

theorem P_ratio (h : ∀ i, 0 ≤ a i) (hi : i < m) (k : ℤ) :
    0 ≤ P (delete a i) m k * P a m k - P (delete a i) m (k-1) * P a m (k+1) := by
  rw [split hi a k,split hi a (k+1),add_sub_cancel_right]
  linarith only [P_minor (delete_nonneg h i) m k k le_rfl]

theorem P_del (h : ∀ i, 0 ≤ a i) (hi : i < m) (k : ℤ) :
    P (delete a i) m k ≤ P a m k := by
  rw [split hi a k]
  exact le_add_of_nonneg_right (mul_nonneg (h _) (P_nonneg (delete_nonneg h _) _ _))
end
end HeatKernel.FirstFoot.Middle
