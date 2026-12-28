/-
The full signed expansion fits strictly below the symmetric carry threshold.
-/
import ClassicalGroups.Denominator

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def totalCap (m h : ℕ) := 11^(m+1)*(m+1).factorial * cap m h

theorem coefficient_cap {h : ℕ} (hH : m+h ≤ 16) :
    (∑ i : Index m, |coeff h i|) ≤ (totalCap m h:ℤ) := by
  suffices ∑ i : Index m, |(coeff h i:ℝ)| ≤ totalCap m h by exact_mod_cast this
  have ha (i : Index m) : |(coeff h i:ℝ)| = |(factor h i.1 i.2.1 i.2.2:ℝ)| := by
    rw [coeff,Int.cast_mul,abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign i.2.1) with h|h <;> simp [h]
  simp only [Index,Fintype.sum_prod_type,ha]
  refine (sum_le_sum fun v _ => sum_le_sum fun σ _ => weight_cap hH v σ).trans_eq ?_
  simp [Spin,totalCap,Fintype.card_perm]
  ring

namespace Plan
def budget (p : Plan) (h : ℕ) :=
  decide (0 < p.samples) && decide (p.m+h ≤ 16) && decide (h ≤ 4) &&
  decide (2*totalCap p.m h < 2^(p.B*p.samples))

theorem budget_ok {p : Plan} {h : ℕ} (hb : p.budget h = true) :
    0 < p.samples ∧ p.m+h ≤ 16 ∧ h ≤ 4 ∧
    2*∑ i : Index p.m, |coeff h i| < p.base^p.samples := by
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨hs,hH⟩,h4⟩,hh⟩ := hb
  refine ⟨hs,hH,h4,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (coefficient_cap hH) (by norm_num)) ?_⟩
  rw [base,← pow_mul]
  exact_mod_cast hh

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
