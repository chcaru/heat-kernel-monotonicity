/-
Uniform approximation by the exponential series, including complex arguments.
-/
import ClassicalGroups.Falling

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem exp_series (x : ℂ) : HasSum (fun j : ℕ => x^j / ↑j.factorial) (Complex.exp x) := by
  simpa only [NormedSpace.expSeries_apply_eq_div,Complex.exp_eq_exp_ℂ] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) x

theorem exp_series_R (x : ℝ) : HasSum (fun j : ℕ => x^j / ↑j.factorial) (exp x) := by
  simpa only [NormedSpace.expSeries_apply_eq_div,Real.exp_eq_exp_ℝ] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x

def model (a b : ℕ) (x : ℂ) := ∑ j ∈ range (b+1), (gapCoeff a b j:ℂ) * (x^j / ↑j.factorial)

theorem model_sum (a b : ℕ) (x : ℂ) :
    HasSum (fun j => (gapCoeff a b j:ℂ) * (x^j / ↑j.factorial)) (model a b x) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp only [mem_range] at hj
  have h : b.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  simp [gapCoeff,h]

variable {a b : ℕ}

theorem model_bound (x : ℂ) (ha : 0 < a) (hb : b ≤ a) : ‖model a b x‖ ≤ exp ‖x‖ := by
  refine (model_sum a b x).norm_le_of_bounded (exp_series_R ‖x‖) fun j => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_bounds j ha hb).1,norm_div,
    norm_pow,Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity) (coeff_bounds j ha hb).2

theorem geometric_term (j : ℕ) {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 16) :
    (j:ℝ)^2 * y^j ≤ y*64^j := by
  have h : (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hj := pow_le_pow_left₀ (by positivity) h 2
  rw [← pow_mul,mul_comm j,pow_mul] at hj
  norm_num at hj
  rcases j with _|j
  · simp [hy]
  rw [pow_succ y]
  calc
    _ ≤ 4^(j+1)*(16^j*y) := by gcongr
    _ = y*4*64^j := by rw [pow_succ,show (64:ℝ) = 4*16 by norm_num,mul_pow];ring
    _ ≤ _ := by rw [pow_succ];nlinarith [mul_nonneg hy (by positivity : 0 ≤ (64:ℝ)^j)]

theorem model_error {x : ℂ} (ha : 0 < a) (hb : b ≤ a) (hx : ‖x‖ ≤ 16) :
    ‖Complex.exp x - model a b x‖ ≤ ((a:ℝ)-b+1) / a * ‖x‖ * exp 64 := by
  refine ((exp_series x).sub (model_sum a b x)).norm_le_of_bounded
    ((exp_series_R 64).mul_left (((a:ℝ)-b+1) / a * ‖x‖)) fun j => ?_
  rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (coeff_bounds j ha hb).2),norm_div,
    norm_pow,Complex.norm_natCast,← mul_div_assoc,← mul_div_assoc]
  have h : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast hb)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := (le_div_iff₀ (show (0:ℝ) < a by positivity)).mpr (coeff_error j ha hb)
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ‖x‖^j)).trans ?_
  have hg := mul_le_mul_of_nonneg_left (geometric_term j (norm_nonneg _) hx)
    (by positivity : (0:ℝ) ≤ ((a:ℝ)-b+1)/a)
  convert hg using 1 <;> ring
end
end HeatKernel.FirstFoot.ShortTime
