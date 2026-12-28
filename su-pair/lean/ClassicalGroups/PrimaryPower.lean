/-
A bound on all lower powers of T for the primary determinant in fixed degree.
-/
import ClassicalGroups.PrimaryTerms

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def leading (p : ℕ) (T : ℝ) : ℂ := (-2*(T:ℂ))^p/p.factorial
def cap (p : ℕ) : ℝ := 2^(p+1)*2^p
def allowance (p : ℕ) (T : ℝ) := (p+1:ℝ)*cap p*T^p/T

theorem cap_pos (p : ℕ) : 0 < cap p := by unfold cap;positivity

theorem smaller_power (hr : r ≤ p+1) (ht : 1 ≤ T) (i : ℕ) (hi : q-i < p) :
    ‖(r.choose i:ℂ)*(-2*(T:ℂ))^(q-i)/(q-i).factorial‖ ≤ cap p*T^p/T := by
  have hT : 0 < T := by linarith
  have hf : 1 ≤ ((q-i).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : (r.choose i:ℝ) ≤ 2^(p+1) := by
    exact_mod_cast (Nat.choose_le_two_pow r i).trans (Nat.pow_le_pow_right (by decide) hr)
  rw [norm_div,norm_mul,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hT,Complex.norm_natCast,Complex.norm_natCast,mul_pow]
  refine (div_le_self (by positivity) hf).trans ?_
  rw [cap,le_div_iff₀ hT]
  rw [← mul_assoc,mul_assoc _ (T^_)]
  apply mul_le_mul (mul_le_mul hc (pow_le_pow_right₀ (by norm_num) hi.le)
    (by positivity) (by positivity)) _ (by positivity) (by positivity)
  rw [← pow_succ]
  exact pow_le_pow_right₀ ht hi

theorem lower_powers (hq : q ≤ p) (hr : r ≤ p+1) (ht : 1 ≤ T) :
    ‖B q r 1 (T:ℂ) - (if q = p then leading p T else 0)‖ ≤ allowance p T := by
  let c : ℂ := if q = p then leading p T else 0
  let term (i : ℕ) := (r.choose i:ℂ)*(-2*(T:ℂ))^(q-i)/(q-i).factorial
  have e : B q r 1 (T:ℂ) - c =
      ∑ i ∈ range (q+1), (term i - if i = 0 then c else 0) := by
    simp [sum_sub_distrib,B,term]
  change ‖B q r 1 (T:ℂ)-c‖ ≤ _
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (cap p*T^p/T) ?_).trans ?_)
  · intro i hi'
    have hi' := mem_range.mp hi'
    by_cases h : i = 0 ∧ q = p
    · obtain ⟨rfl,rfl⟩ := h
      simp [term,c,leading]
      have := cap_pos q
      positivity
    have e0 : (if i = 0 then c else 0) = 0 := by
      by_cases hi : i = 0
      · rw [if_pos hi]
        exact if_neg (fun h' => h ⟨hi,h'⟩)
      simp [hi]
    rw [e0,sub_zero]
    exact smaller_power hr ht _ (by omega)
  rw [card_range,nsmul_eq_mul,allowance,← mul_div_assoc,← mul_assoc]
  have := cap_pos p
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by push_cast;gcongr) (by positivity)) (by positivity))
      (by positivity)
end
end HeatKernel.FirstFoot.Cold
