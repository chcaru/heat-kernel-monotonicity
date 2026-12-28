/-
Taylor coefficients at the pole. The dual three-term relation turns
time derivatives into a fixed triangular array of spatial coefficients.
-/
import ClassicalGroups.Modes
import ClassicalGroups.Newton

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ}

theorem basis_one (k : ℕ) (j : Fin r) : basis (1 : Fin r → ℝ) k j = (k.choose j.val:ℝ) := by
  induction k generalizing r with
  | zero =>
    by_cases h : 0 < j.val
    · rw [basis_vanish _ h, Nat.choose_eq_zero_of_lt h,Nat.cast_zero]
    rw [show 0 = j.val by omega,basis_diag,Nat.choose_self,Nat.cast_one]
  | succ k ih =>
    cases r with
    | zero => exact Fin.elim0 j
    | succ r =>
      cases j using Fin.cases with
      | zero => simp
      | succ i =>
        rw [basis_step, show Fin.tail (1 : Fin (r+1) → ℝ) = (1 : Fin r → ℝ) by rfl, ih, ih,
          Fin.val_succ,Nat.choose_succ_succ,Nat.cast_add,Pi.one_apply,one_mul,add_comm]

def bin (n k : ℕ) := G.scale k * (k.choose n : ℝ)

def gap (n : ℕ) := ((n:ℝ)+1) * (n+1+G.shift-G.alpha)

theorem gap_pos (n : ℕ) : 0 < G.gap n := by
  have h : G.alpha < 1 + (G.shift:ℝ) := by cases G <;> norm_num [shift,alpha]
  exact mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem choose_left (k n : ℕ) :
    (k:ℝ) * ((k-1).choose n:ℝ) = ((k:ℝ)-n) * (k.choose n:ℝ) := by
  cases k with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k =>
    rw [Nat.succ_sub_one]
    rcases le_or_gt n (k+1) with h|h
    · have he := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq k n)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at he
      simpa [mul_comm] using he
    simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show k < n by omega)]

theorem choose_right (k n : ℕ) :
    ((n:ℝ)+1) * (k.choose (n+1):ℝ) = ((k:ℝ)-n) * (k.choose n:ℝ) := by
  rcases le_or_gt n k with h|h
  · have he := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq k n)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at he
    simpa [mul_comm] using he
  simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show k < n+1 by omega)]

theorem bin_action (n k : ℕ) :
    G.rate k * (G.bin n (k-1) - G.bin n k) =
      -G.rate n * G.bin n k - G.gap n * G.bin (n+1) k := by
  unfold bin gap
  rw [mul_sub,← mul_assoc,scale_rate,rate,rate]
  linear_combination
    ((k:ℝ)-1+G.alpha) * G.scale k * choose_left k n +
    ((n:ℝ)+1+G.shift-G.alpha) * G.scale k * choose_right k n

def endpoint (j n : ℕ) := G.expand j (G.bin n)

theorem endpoint_zero (j : ℕ) : G.endpoint j 0 = G.mode j 1 := by simp [endpoint,mode,expand,bin,q]

theorem endpoint_step (j n : ℕ) :
    G.gap n * G.endpoint j (n+1) = (G.rate j - G.rate n) * G.endpoint j n := by
  have h := G.expand_eigen j (G.bin n)
  unfold endpoint
  have he : -G.rate n * G.expand j (G.bin n) - G.gap n * G.expand j (G.bin (n+1)) =
      -G.rate j * G.expand j (G.bin n) := by
    rw [← h]
    simp only [expand,bin_action,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  linarith


theorem endpoint_diag (j : ℕ) : G.endpoint j j = G.coeff j j * G.scale j := by
  rw [endpoint,expand,sum_eq_single j]
  · simp [bin]
  · intro k hk ne
    have hh := mem_range.mp hk
    simp [bin, Nat.choose_eq_zero_of_lt (show k < j by omega)]
  · simp

theorem endpoint_vanish {j n : ℕ} (h : j < n) : G.endpoint j n = 0 := by
  unfold endpoint expand
  apply sum_eq_zero
  intro k hk
  have hh := mem_range.mp hk
  simp [bin, Nat.choose_eq_zero_of_lt (show k < n by omega)]

theorem endpoint_pos {j n : ℕ} (h : n ≤ j) : 0 < G.endpoint j n := by
  induction h using Nat.decreasingInduction with
  | self => rw [endpoint_diag]; exact mul_pos (G.coeff_pos _) (G.scale_pos _)
  | of_succ i hi ih =>
    have he := mul_pos (G.gap_pos i) ih
    rw [endpoint_step] at he
    exact pos_of_mul_pos_right he (sub_nonneg.mpr (G.rate_mono.monotone
      (Nat.le_of_lt hi)))

theorem mode_pole_pos (j : ℕ) : 0 < G.mode j 1 := by
  rw [← endpoint_zero]
  exact G.endpoint_pos (Nat.zero_le j)
end Family
end
end HeatKernel.ClassicalGroups
