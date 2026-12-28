/-
Cut one block out of an integer sum of signed monomials, allowing carries from all lower blocks.
-/
import ClassicalGroups.BalancedDigits

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {ι : Type} {u : Finset ι} {a : ι → ℤ} {b y : ℤ}

theorem round (s x z v : ℤ) (hx : 0 < x) (hs : 2*|s| < x)
    (h : s+x*z ≡ v [ZMOD x*y]) : (v+x/2)/x ≡ z [ZMOD y] := by
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp h
  rw [show v+x/2 = (s+x/2)+x*(z+y*d) by linarith,Int.add_mul_ediv_left _ _ hx.ne',
    Int.ediv_eq_zero_of_lt (by have := neg_le_abs s;omega) (by have := le_abs_self s;omega),zero_add]
  exact Int.add_mul_emod_self_left _ _ _

def below (a : ι → ℤ) (d : ι → ℕ) (l : ℕ) (b : ℤ) (i : ι) :=
  if d i < l then a i*b^d i else 0

def block (a : ι → ℤ) (d : ι → ℕ) (l n : ℕ) (b : ℤ) (i : ι) :=
  if l ≤ d i ∧ d i < l+n then a i*b^(d i-l) else 0

theorem cut {v : ℤ} {l : ℕ} {d : ι → ℕ}
    (hb : 0 < b) (hm : 2*(∑ i ∈ u, |a i|) < b)
    (he : (∑ i ∈ u, a i*b^d i) ≡ v [ZMOD b^(l+n)]) :
    (v+b^l/2)/b^l ≡ ∑ i ∈ u, block a d l n b i [ZMOD b^n] := by
  apply round (∑ i ∈ u, below a d l b i) _ _ _ (by positivity)
  · by_cases hl : l = 0
    · simp [below,hl]
    have hi : 2*∑ i ∈ u, |below a d l b i| ≤ 2*((∑ i ∈ u, |a i|)*b^(l-1)) := by
      rw [sum_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun i _ => ?_
      rw [below]
      split
      · rw [abs_mul,abs_pow,abs_of_pos hb]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by omega)) (abs_nonneg _)
      rw [abs_zero];positivity
    have hh := mul_lt_mul_of_pos_right hm (show 0 < b^(l-1) by positivity)
    rw [← pow_succ',Nat.sub_add_cancel (by omega)] at hh
    linarith only [abs_sum_le_sum_abs (below a d l b) u,hi,hh]
  rw [← pow_add,mul_sum,← sum_add_distrib]
  refine Int.ModEq.trans (Int.ModEq.sum fun i _ => ?_) he
  rw [below,block]
  split_ifs with h hh hh
  · omega
  · rw [mul_zero,add_zero]
  · rw [zero_add,mul_left_comm,← pow_add,Nat.add_sub_of_le hh.1]
  rw [mul_zero,zero_add,Int.modEq_iff_dvd,sub_zero]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : l+n ≤ d i)) _
end
end HeatKernel.FirstFoot.CentralCheck
