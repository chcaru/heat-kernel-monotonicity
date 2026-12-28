/-
Sensitivity of adjacent odds under a simultaneous change of the Bernoulli parameters.
-/
import ClassicalGroups.OddsPolynomial

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} {z : ℂ}


variable {a : ℝ → ℕ → ℝ} {v : ℕ → ℝ}

def variation (a v : ℕ → ℝ) (m : ℕ) (k : ℤ) :=
  ∑ i ∈ range m, v i * P (delete a i) m (k-1)

theorem variation_succ (a v : ℕ → ℝ) (m : ℕ) (k : ℤ) :
    variation a v (m+1) k = variation a v m k +
      (v m * P a m (k-1) + a m * variation a v m (k-1)) := by
  have he : P (delete a m) (m+1) (k-1) = P a m (k-1) := by
    simp [P,outside le_rfl,delete]
  rw [variation,sum_range_succ,he,variation,variation,mul_sum]
  rw [add_comm (v m * _),← add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hh : delete a i m = a m := if_neg (mem_range.mp hi).ne'
  simp only [P,hh]
  ring

theorem dP (h : ∀ i, HasDerivAt (fun t => a t i) (v i) T) (m : ℕ) (k : ℤ) :
    HasDerivAt (fun t => P (a t) m k) (variation (a T) v m k) T := by
  induction m generalizing k with
  | zero => simpa [P,variation] using hasDerivAt_const T (if k = 0 then (1:ℝ) else 0)
  | succ m ih =>
    rw [variation_succ]
    exact (ih k).fun_add ((h m).fun_mul (ih (k-1)))

theorem adj_cost {a c : ℕ → ℝ} (h : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hv : ∀ i, -(c i)*a i ≤ v i) (m : ℕ) (k : ℤ) :
    -(∑ i ∈ range m, c i*a i) * (P a m k)^2 ≤
      variation a v m (k+1) * P a m k - variation a v m k * P a m (k+1) := by
  simp only [variation,add_sub_cancel_right,neg_mul,← sum_neg_distrib,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := mem_range.mp hi
  have hm := P_ratio h hh k
  have he : P (delete a i) m k * P a m k -
      P (delete a i) m (k-1) * P a m (k+1) ≤ P a m k ^ 2 := by
    rw [sq]
    exact (sub_le_self _
      (mul_nonneg (P_nonneg (delete_nonneg h _) _ _) (P_nonneg h _ _))).trans
      (mul_le_mul_of_nonneg_right (P_del h hh k) (P_nonneg h _ _))
  linarith only [mul_le_mul_of_nonneg_right (hv i) hm,
    mul_le_mul_of_nonneg_left he (mul_nonneg (hc i) (h i))]


theorem ratio_slope {c : ℕ → ℝ} {m : ℕ} {k : ℤ}
    (ha : ∀ i, 0 ≤ a T i) (h : ∀ i, HasDerivAt (fun t => a t i) (v i) T)
    (hc : ∀ i, 0 ≤ c i) (hv : ∀ i, -(c i)*a T i ≤ v i)
    (h0 : 0 < P (a T) m k)
    (he : (∑ i ∈ range m, c i*a T i) * P (a T) m k ≤ P (a T) m (k+1)) :
    ∃ d : ℝ, HasDerivAt (fun t => exp t * (P (a t) m (k+1) / P (a t) m k)) d T ∧ 0 ≤ d := by
  have h' := adj_cost ha hc hv m k
  refine ⟨_,(hasDerivAt_exp T).fun_mul ((dP h m (k+1)).div (dP h m k) h0.ne'),?_⟩
  rw [← mul_add]
  apply mul_nonneg (exp_pos _).le
  field_simp
  linarith only [h',mul_le_mul_of_nonneg_right he h0.le]

theorem lower_from_symmetry {a : ℕ → ℝ} {m : ℕ} (ha : ∀ i, 0 ≤ a i)
    (h0 : a 0 ≤ 1) (hm : 0 < m) (k : ℤ) (h : P a m (k-1) = P a m (k+1)) :
    a 0 * P a m k ≤ 2 * P a m (k+1) := by
  have hl := P_del ha hm (k-1)
  rw [h] at hl
  have hc : a 0 ^ 2 * P (delete a 0) m (k-1) ≤ P a m (k+1) :=
    le_trans (mul_le_of_le_one_left (P_nonneg (delete_nonneg ha 0) _ _)
      (pow_le_one₀ (ha 0) h0)) hl
  have hh := split hm a (k+1)
  rw [add_sub_cancel_right] at hh
  rw [split hm a k]
  linarith only [hh,hc,P_nonneg (delete_nonneg ha 0) m (k+1)]
end
end HeatKernel.FirstFoot.Middle
