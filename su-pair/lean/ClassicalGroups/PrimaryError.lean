/-
Control of the stripped analytic numerator on a disk separated from the origin.
-/
import ClassicalGroups.PrimaryPower

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def mainTerm (p : ℕ) (T : ℝ) (s : ℂ) := (s^(p+1)-s^p)*leading p T

theorem power_error (hq : q ≤ p) (ht : 1 ≤ T) (hs : ‖s‖ ≤ 1) :
    ‖part (p+1) T s q - (if q = p then mainTerm p T s else 0)‖ ≤ 2*allowance p T := by
  let a := if q = p then leading p T else 0
  have e : part (p+1) T s q - (if q = p then mainTerm p T s else 0) =
      s^(p+1)*(B q q 1 (T:ℂ)-a)-s^q*(B q (p+1) 1 (T:ℂ)-a) := by
    unfold part a
    split_ifs with h
    · subst q
      unfold mainTerm
      ring
    ring
  rw [e,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul,norm_pow]
  · exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hs)).trans (lower_powers hq (by omega) ht)
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hs)).trans (lower_powers hq le_rfl ht)

theorem primary_error (p : ℕ) (ht : 1 ≤ T) (hs : ‖s‖ ≤ 1) :
    ‖(∑ q ∈ range (p+1), part (p+1) T s q)-mainTerm p T s‖ ≤
      (p+1:ℝ)*(2*allowance p T) := by
  have h := (norm_sum_le (range (p+1)) (fun q => part (p+1) T s q -
    (if q = p then mainTerm p T s else 0))).trans (sum_le_card_nsmul _ _ (2*allowance p T)
      (fun q hq => power_error (by have := mem_range.mp hq;omega) ht hs))
  simpa [sum_sub_distrib,nsmul_eq_mul] using h

theorem exp_decay (x : ℝ) (hx : 0 < x) : exp (-x) ≤ 1/x := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [add_one_le_exp x])

theorem last_error (m : ℕ) (ht : 0 < T) (hs : ‖s‖ ≤ 1) (hd : 1 ≤ 2*(m:ℝ)*s.re) :
    ‖(1+s)^m*Complex.exp (-2*T*s)‖ ≤ 2^m*((m:ℝ)/T) := by
  have hm : (0:ℝ) < m := by
    contrapose! hd
    have he : (m:ℝ) = 0 := le_antisymm hd (by positivity)
    rw [he];norm_num
  rw [norm_mul,norm_pow,Complex.norm_exp]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by
    linarith [norm_add_le (1:ℂ) s,norm_one (α:=ℂ)]) _) _ (by positivity) (by positivity)
  have he : ((-2:ℂ)*T*s).re ≤ -(T/m) := by
    simp only [Complex.mul_re,Complex.neg_re,Complex.re_ofNat,Complex.ofReal_re,
      Complex.mul_im,Complex.neg_im,Complex.im_ofNat,Complex.ofReal_im]
    rw [le_neg,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left hd ht.le]
  exact ((exp_le_exp.mpr he).trans (exp_decay _ (by positivity))).trans_eq (by field_simp)
end
end HeatKernel.FirstFoot.Cold
