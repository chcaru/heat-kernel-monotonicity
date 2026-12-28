/-
Quantitative lower bounds for the logarithmic slope of the actual pole heat kernel.
-/
import ClassicalGroups.MoveBounds

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem first_bounds (hn : 2 ≤ n) :
    0 < first n ∧ (n:ℝ)/2 ≤ first n ∧ first n ≤ n ∧ n * first n = (n:ℝ)^2-1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  refine ⟨first_pos hn,?_⟩
  rw [first,le_div_iff₀ hp,div_le_iff₀ hp,mul_div_cancel₀ _ hp.ne']
  exact ⟨by nlinarith,by nlinarith,rfl⟩

theorem small (hn : 3 ≤ n) (b : Fin n) (ht : 0 < t) (hu : n*t ≤ 1)
    (h : 16*π^2/(n:ℝ)^2 ≤ t) : 3*π^2 < t^2 * Middle.energy n t := by
  obtain ⟨hp,_,hc,he⟩ := first_bounds (show 2 ≤ n by omega)
  have hm : t*first n ≤ 1 := by nlinarith
  have ha := criterion b ht (valid_small ht)
  unfold polynomial at ha
  have hh : 1/t ≤ 2/t - first n := by
    field_simp
    linarith
  have hf := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (n:ℝ)*first n by positivity)
  have hi : n * first n / t ≤ 4*Middle.energy n t := by
    rw [div_eq_mul_one_div]
    linarith
  have hj := (div_le_iff₀ ht).mp hi
  rw [he] at hj
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hh' := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp h
  have hs : 7*t ≤ (n:ℝ)^2*t := mul_le_mul_of_nonneg_right (by nlinarith) ht.le
  linarith [mul_le_mul_of_nonneg_right hj ht.le,sq_pos_of_pos pi_pos]

theorem exponential (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t) :
    (n:ℝ)^3*exp (-(n*t)) /128 ≤ Middle.energy n t := by
  obtain ⟨hp,hl,hu,_⟩ := first_bounds hn
  have ha := criterion b ht (valid_exp ht hp.le
    (show t*first n ≤ n*t by nlinarith))
  unfold polynomial at ha
  have he := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)/2) hl 2
  linarith [mul_le_mul_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ n*exp (-(n*t)))]
end
end HeatKernel.FirstFoot.Moves
