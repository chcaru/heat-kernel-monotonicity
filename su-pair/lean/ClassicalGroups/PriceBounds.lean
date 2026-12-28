/-
Check the exponential discount and the enclosure for pi squared without floating point operations.
-/
import ClassicalGroups.Discount

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def eFloor : ℕ := 27182818284590452353602874713526624977572

set_option maxHeartbeats 1200000 in
theorem e_enclosure :
    (eFloor:ℝ)/10^40 ≤ exp 1 ∧ exp 1 ≤ ((eFloor:ℝ)+1)/10^40 := by
  constructor
  · refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 37)
    norm_num [eFloor,sum_range_succ,Nat.factorial]
  refine le_trans (exp_bound' (by norm_num : (0:ℝ) ≤ 1) le_rfl (n:=37) (by decide)) ?_
  norm_num [eFloor,sum_range_succ,Nat.factorial]

theorem pi_enclosure : (lowerPi:ℝ)/digits ≤ π^2 ∧ π^2 ≤ ((lowerPi:ℝ)+1)/digits := by
  have ha := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  have hb := pow_le_pow_left₀ pi_pos.le Real.pi_lt_d20.le 2
  norm_num [lowerPi,digits] at *
  constructor <;> linarith

def fair (n : ℕ) (Q : ℤ) := decide (0 ≤ Q) &&
    decide (Q*((eFloor:ℤ)+1)^(2*n) ≤ precision*(10^40)^(2*n)) &&
    decide (precision*(10^40)^(2*n) ≤ (Q+1)*(eFloor:ℤ)^(2*n))

theorem price_valid {Q : ℤ} (h : fair n Q = true) : Price (n:ℤ) Q := by
  simp only [fair,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hQ,ha⟩,hb⟩ := h
  have hP : (0:ℝ) < precision := by unfold precision;positivity
  have he : exp (-2*((n:ℤ):ℝ)) = 1/exp 1^(2*n) := by
    rw [← exp_nat_mul,one_div,← exp_neg]
    push_cast
    ring_nf
  unfold Price
  rw [he]
  have hq : (0:ℝ) ≤ Q := by exact_mod_cast hQ
  refine ⟨hQ,?_,?_⟩
  · rw [div_le_div_iff₀ hP (by positivity),one_mul]
    have he' := pow_le_pow_left₀ (exp_pos _).le e_enclosure.2 (2*n)
    refine (mul_le_mul_of_nonneg_left he' hq).trans ?_
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast ha
  rw [div_le_div_iff₀ (by positivity) hP,one_mul]
  have he' := pow_le_pow_left₀ (by positivity) e_enclosure.1 (2*n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by positivity))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast hb
end
end HeatKernel.FirstFoot.CentralCheck
