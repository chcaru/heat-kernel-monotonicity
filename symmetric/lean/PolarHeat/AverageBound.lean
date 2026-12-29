/-
A uniform bound for the error of a single non-negligible lift.
-/
import PolarHeat.TraceSemigroup

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric

variable {A X : Type} [MetricSpace A] [MetricSpace X] {p : A → X}
    {ι : Type} [Fintype ι] {U : ι → A ≃ᵢ A} {K : ℝ → A → A → ℝ}


namespace FiniteCover
variable (c : FiniteCover p U)

lemma average_bound [Nonempty ι] {C A t : ℝ} (ht : 0 < t) (u v : ι → ℝ)
    (j : ι) (hv : ∀ i, 0 ≤ v i)
    (hu : |u j - A| ≤ C*t*(v j+t)) (ho : ∀ i,i ≠ j → |u i| ≤ t^2) :
    |(Fintype.card ι : ℝ)⁻¹ * (∑ i,u i) - (Fintype.card ι : ℝ)⁻¹ * A| ≤
    max 1 C*t*((Fintype.card ι : ℝ)⁻¹ * (∑ i,v i) + t) := by
  classical
  have h (i : ι) : |u i - (if i = j then A else 0)| ≤ max 1 C*t*(v i+t) := by
    by_cases hi : i = j
    · subst i
      rw [if_pos rfl]
      exact hu.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le) (add_nonneg (hv _) ht.le))
    rw [if_neg hi,sub_zero]
    apply le_trans (ho _ hi)
    rw [sq]
    exact mul_le_mul (le_mul_of_one_le_left ht.le (le_max_left ..))
      (le_add_of_nonneg_left (hv _)) ht.le (by positivity)
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => h i)
  have hc := card_pos (ι := ι)
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ j), ← mul_sum, sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul] at hh
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hc)]
  refine (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hc).le).trans (le_of_eq ?_)
  field_simp

end FiniteCover
end
end PolarHeat
