/-
Exponential upper bound for the pole heat kernel at the spectral cutoff.
-/
import ClassicalGroups.Coding

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def bound (n : ℕ) := Moves.window n-6

theorem pole_min (hn : 0 < n) (ht : 0 < t) : 1 ≤ Middle.pole n t := by
  have he : density (n := n) t ≤ fun _ => Middle.pole n t := by
    intro g
    by_cases h : g = 1
    · exact h ▸ le_rfl
    exact (SmallRanks.peak_strict hn ht h).le
  have h := MeasureTheory.integral_mono (MatrixHeat.haar_integrable hn (density_cont hn ht))
    (MatrixHeat.haar_integrable hn continuous_const) he
  simpa [MatrixHeat.haar_mass hn ht] using h

theorem pole_reserve (hn : 0 < n) {u : ℝ} (hu : 128 ≤ u) :
    Middle.pole n (u/n) ≤ ((1-fuel u)⁻¹ ^ (n^2))^2 * ((1-exp (-16))⁻¹ ^ n) := by
  have ht : 0 < u/n := div_pos (by linarith) (by positivity)
  let f := fun m : Label n => Transitions.mass (u/n) m.val
  have hf := pole_sum (⟨0,hn⟩ : Fin n) ht
  have hh : Function.support f ⊆ {m : Label n | size m.val ≠ 0} := by
    intro m h
    exact fun e => h (by simp [f,Transitions.mass,e])
  have h := reserve_sum hn hu
  rw [← hf.tsum_eq,← tsum_subtype_eq_of_support_subset hh,← h.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj (record u) (record_inj _) (fun c _ => reserve_nn _ c)
    (record_pay hn hu) (hf.summable.subtype _) h.summable

theorem inverse_bound {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1/2) (m : ℕ) :
    (1-x)⁻¹ ^ m ≤ exp (m*(2*x)) := by
  rw [exp_nat_mul]
  refine pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) ?_ _
  refine le_trans ?_ (add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x)]
  nlinarith

theorem small_price {x : ℝ} (h : x ≤ -13) : exp x ≤ 1/128 := by
  have he := pow_div_factorial_le_exp 13 (by norm_num) 3
  norm_num at he
  refine (exp_le_exp.mpr h).trans ?_
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem pole_ceiling (hn : 0 < n) (h : 128 ≤ bound n) :
    Middle.pole n (bound n/n) ≤ exp (n/16) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : n*fuel (bound n) ≤ 1/128 := by
    have he' : -(bound n-1) = -13-log (n:ℝ) := by rw [bound,Moves.window];ring
    rw [fuel,he',exp_sub,exp_log (by positivity : (0:ℝ) < n)]
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact small_price le_rfl
  have hx : 0 < fuel (bound n) := exp_pos _
  have hy := small_price (by norm_num : (-16:ℝ) ≤ -13)
  have hf := inverse_bound hx.le (by nlinarith) (n^2)
  have hg := inverse_bound (exp_pos (-16)).le (by linarith) n
  refine (pole_reserve hn h).trans ?_
  have hh : 0 ≤ (1-exp (-16))⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr (by linarith)) _
  refine (mul_le_mul (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr (by nlinarith)) _) hf 2)
    hg hh (by positivity)).trans ?_
  rw [sq,← exp_add,← exp_add,exp_le_exp,Nat.cast_pow]
  linarith [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ n)]
end
end HeatKernel.FirstFoot.LateTime
