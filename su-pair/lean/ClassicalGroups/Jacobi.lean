/-
Triangular Jacobi coefficients. In the basis qₖ = (b)ₖ/(a)ₖ x^k,
mode j has coordinates coeff j k. The inverse triangle is cutoff.
Both statements hold for each of the three classical root systems.
-/
import ClassicalGroups.Parameters

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

/-- Coefficient of qₖ in the jth eigenpolynomial. -/
def coeff (j k : ℕ) : ℝ :=
  if k ≤ j then (G.cutoff j j)⁻¹ * ∏ i ∈ Ico k j, G.rate (i+1) / (G.rate i - G.rate j)
  else 0

variable {j k m : ℕ}

theorem coeff_diag (k : ℕ) : G.coeff k k = (G.cutoff k k)⁻¹ := by
  simp [coeff]

theorem coeff_pos (k : ℕ) : 0 < G.coeff k k := by
  rw [coeff_diag]
  exact inv_pos.mpr (G.cutoff_pos le_rfl)

theorem coeff_vanish (h : j < k) : G.coeff j k = 0 := by
  simp [coeff,not_le.mpr h]

theorem coeff_rate (j k : ℕ) :
    (G.rate k - G.rate j) * G.coeff j k = G.rate (k+1) * G.coeff j (k+1) := by
  rcases lt_trichotomy k j with h|rfl|h
  · have hne := sub_ne_zero.mpr (G.rate_mono h).ne
    rw [coeff,if_pos h.le,prod_eq_prod_Ico_succ_bot h,coeff,if_pos (Nat.succ_le_of_lt h)]
    field_simp
  · simp [G.coeff_vanish (Nat.lt_succ_self _)]
  rw [G.coeff_vanish h,G.coeff_vanish (h.trans (Nat.lt_succ_self _))]
  simp

theorem coeff_bound (j k : ℕ) :
    |G.coeff j k| ≤ (j.choose k:ℝ) * (G.cutoff j j)⁻¹ := by
  by_cases hk : k ≤ j
  case neg =>
    rw [G.coeff_vanish (lt_of_not_ge hk),abs_zero]
    exact mul_nonneg (by positivity) (inv_nonneg.mpr (G.cutoff_nn _ _))
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [coeff_diag,Nat.choose_self,Nat.cast_one,one_mul,
      abs_of_pos (inv_pos.mpr (G.cutoff_pos le_rfl))]
  | of_succ i hi ih =>
    have h0 : 0 < G.rate j - G.rate i := sub_pos.mpr (G.rate_mono hi)
    apply le_of_mul_le_mul_left _ h0
    have he := congrArg abs (G.coeff_rate j i)
    rw [abs_mul, abs_of_neg (sub_neg.mpr (G.rate_mono hi)),neg_sub,
      abs_mul,abs_of_pos (G.rate_pos (by omega))] at he
    rw [he]
    refine (mul_le_mul_of_nonneg_left ih (G.rate_nn _)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (G.cutoff_nn _ _))
    have hs := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq j i)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi.le] at hs
    rw [rate_diff,rate]
    calc
      _ = (j.choose i:ℝ) * (j - (i:ℝ)) * (↑(i+1:ℕ) + (G.shift:ℝ)) := by rw [← hs]; ring
      _ ≤ (j.choose i:ℝ) * (j - (i:ℝ)) * (j + (i:ℝ) + (G.shift:ℝ)) := by
        have hij : (i:ℝ) < j := by exact_mod_cast hi
        have hi' : ((i+1:ℕ) : ℝ) ≤ j := by exact_mod_cast hi
        exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α:=ℝ) i)])
          (mul_nonneg (by positivity) (sub_nonneg.mpr hij.le))
      _ = _ := by ring


theorem coeff_exp (j k : ℕ) : |G.coeff j k| ≤ 2^G.shift * 8^j := by
  refine (G.coeff_bound j k).trans ?_
  have h : (j.choose k:ℝ) ≤ 2^j := by exact_mod_cast Nat.choose_le_two_pow j k
  refine (mul_le_mul h (G.cutoff_diag_bound j) (inv_nonneg.mpr (G.cutoff_nn _ _))
    (by positivity)).trans ?_
  rw [pow_add,pow_add,show (8:ℝ) = 2*2*2 by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

def entry (m k : ℕ) := ∑ j ∈ range (m+1), G.cutoff m j * G.coeff j k

theorem entry_diag (k : ℕ) : G.entry k k = 1 := by
  rw [entry, sum_range_succ, G.coeff_diag, mul_inv_cancel₀ (G.cutoff_pos le_rfl).ne']
  rw [sum_eq_zero,zero_add]
  exact fun j hj => by rw [G.coeff_vanish (mem_range.mp hj),mul_zero]

theorem entry_vanish (h : m < k) : G.entry m k = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [G.coeff_vanish ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt h),mul_zero]

theorem entry_rate (m k : ℕ) :
    G.rate (m+1) * G.entry m k =
    (G.rate (m+1) - G.rate k) * G.entry (m+1) k + G.rate (k+1) * G.entry (m+1) (k+1) := by
  have e : G.entry m k = ∑ j ∈ range (m+1+1), G.cutoff m j * G.coeff j k := by
    rw [sum_range_succ, G.cutoff_vanish (Nat.lt_succ_self _), zero_mul, add_zero]
    rfl
  rw [e,entry,entry,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,G.cutoff_rate]
  linear_combination G.cutoff (m+1) j * G.coeff_rate j k

theorem entry_below (h : k < m) : G.entry m k = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    replace h : k ≤ m := Nat.le_of_lt_succ h
    induction h using Nat.decreasingInduction with
    | self =>
      have he := G.entry_rate m m
      rw [entry_diag,entry_diag,mul_one] at he
      exact (mul_eq_zero.mp (show (G.rate (m+1)-G.rate m)*G.entry (m+1) m = 0 by
        linarith)).resolve_left (sub_ne_zero.mpr (G.rate_mono (Nat.lt_succ_self m)).ne')
    | of_succ i hi ih' =>
      have he := G.entry_rate m i
      rw [ih hi,ih',mul_zero,mul_zero,add_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left
        (sub_ne_zero.mpr (G.rate_mono (hi.trans (Nat.lt_succ_self m))).ne')

theorem inverse_formula (m k : ℕ) :
    (∑ j ∈ range (m+1), G.cutoff m j * G.coeff j k) = if m = k then 1 else 0 := by
  change G.entry m k = _
  rcases lt_trichotomy m k with h|rfl|h
  · rw [G.entry_vanish h, if_neg h.ne]
  · rw [G.entry_diag,if_pos rfl]
  rw [G.entry_below h, if_neg h.ne']
end Family
end
end HeatKernel.ClassicalGroups
