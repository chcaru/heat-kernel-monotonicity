/-
Column sums for the rescaled determinant, including the unshifted column.
-/
import ClassicalGroups.UnitColumns

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def weight (i : Fin (m+1)) := (2:ℝ)^consecutive (m+1) i

theorem zero_col (a q m : ℕ) (T : ℝ) (hq : q = 0 ∨ a = m) :
    (∑ i : Fin (m+1), weight i * |B (a+q) (consecutive (m+1) i) (0:ℝ) T|) ≤ 2^a := by
  by_cases h : ∃ i : Fin (m+1), consecutive (m+1) i = a+q
  · obtain ⟨i,hi⟩ := h
    have hh := index_lt i
    have h0 : q = 0 := by omega
    rw [h0,add_zero] at hi ⊢
    rw [← hi]
    simp [B_zero,index_inj.eq_iff,abs_ite,mul_ite,weight]
  push Not at h
  simp [B_zero,h]

theorem column (w : Scale m T z) (hh : tilt m + 1 ≤ m/3) (k : ℤ)
    (ha : a ≤ m) (hq : q = 0 ∨ a = m) :
    (∑ i : Fin (m+1), weight i * |B (a+q) (consecutive (m+1) i) (k:ℝ) T|) *
        exp ((tilt m-T)*(k:ℝ)^2) ≤ 2^a * (14^q * (portion m T k * share m k)) := by
  by_cases hk : k = 0
  · simp only [hk,Int.cast_zero,zero_pow (by decide : 2≠0),mul_zero,exp_zero,mul_one,portion,
      if_true,one_mul,share,neg_zero]
    refine (zero_col a q m T hq).trans (le_mul_of_one_le_right (by positivity) ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (by positivity))
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _
    (2^a * (14^q * (m^2 * W m T * exp (1-(k:ℝ)^2)))) (fun i _ =>
      every_shift w hh hk ha (Nat.le_of_lt_succ (index_lt i)) hq)).trans ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,portion,if_neg hk,share,if_neg hk,zero_add,
    exp_sub,exp_neg]
  have hm := w.rank
  have hb : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := W_pos w
  have hv : ↑(m+1:ℕ)*exp 1 ≤ 6*(m:ℝ) := by push_cast;nlinarith [exp_one_lt_d9]
  convert mul_le_mul_of_nonneg_right hv
      (show 0 ≤ 2^a*14^q*m^2*W m T/exp ((k:ℝ)^2) by positivity) using 1
  · push_cast;ring
  field_simp
end
end HeatKernel.FirstFoot.Layer
