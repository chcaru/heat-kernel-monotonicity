/-
Selected inequalities from Proposition 5.1 and Appendix A.

Run "lake env lean Bounds.lean" in this directory. The proofs concern
real inequalities. The Weyl formulas, the PDE argument, the counting
of weights and lifts, and the analytic remainder estimates are not
formalized here.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Real

namespace HeatKernel.Bounds

/-- The sign of the logarithmic derivative of the leading amplitude, divided by m. -/
theorem amplitude_sign (m : ℝ) (hm : m = 3 ∨ 4 ≤ m) :
    m - 1 - 1/(m-1) - π * cos (π/m) / sin (π/m) < 0 := by
  have hm3 : 3 ≤ m := by rcases hm with h | h <;> linarith
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hcos : 1 - 1/(m-1) ≤ cos (π/m) := by
    rcases hm with h | h
    · rw [h, Real.cos_pi_div_three]; norm_num
    have hpi : π^2 < 32/3 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hsq : (π/m)^2 / 2 ≤ 1/(m-1) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hpi.le hm1.le, sq_nonneg (m-4)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := π/m)]
  have hc : 0 < cos (π/m) := by
    have hhalf : 1/(m-1) ≤ 1/2 := by
      rw [div_le_div_iff₀ hm1 (by norm_num : (0:ℝ) < 2)]
      linarith
    linarith
  have hp : 0 < π/m := div_pos pi_pos hm0
  have hs : 0 < sin (π/m) :=
    Real.sin_pos_of_pos_of_lt_pi hp ((div_lt_iff₀ hm0).2 (by nlinarith [pi_pos]))
  have ht : m * cos (π/m) < π * cos (π/m) / sin (π/m) := by
    rw [lt_div_iff₀ hs]
    have hsm := (lt_div_iff₀ hm0).1 (Real.sin_lt hp)
    nlinarith [mul_lt_mul_of_pos_right hsm hc]
  have he : m - 1 - 1/(m-1) = m * (1 - 1/(m-1)) := by field_simp; ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hcos hm0.le]

/-- Bounds fixing the time and angular constants in the small-time formula. -/
theorem constants :
    (39:ℝ)/4 < π^2 ∧ 108/5 < 4*π*√3 ∧ 4*π*√3 < 22 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs1 : (1.73:ℝ) < √3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hs2 : √3 < (1.74:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  refine ⟨?_,?_,?_⟩
  · nlinarith [Real.pi_gt_d2]
  · nlinarith [Real.pi_gt_d2, mul_pos (sub_pos.mpr Real.pi_gt_d2) (sub_pos.mpr hs1)]
  · nlinarith [Real.pi_lt_d2, mul_pos (sub_pos.mpr Real.pi_lt_d2) (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))]

theorem exp_lower : (600:ℝ) < Real.exp (13/2) := by
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13/2) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem q_upper (t : ℝ) (ht : 1 ≤ t) : Real.exp (-t/4) < 39/50 := by
  have he : (50:ℝ)/39 < Real.exp (1/4) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have he' := he.trans_le (Real.exp_le_exp.mpr (by linarith : (1:ℝ)/4 ≤ t/4))
  rw [neg_div, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith

/-- The strict elementary bound on each weighted exponential in Appendix A.1. -/
theorem gaussian_bound (T : ℝ) (a l : ℕ) (hT : (39:ℝ)/4 ≤ T)
    (ha : a ≤ 4) (hl : 1 ≤ l) :
    T^a * Real.exp (-2*l*T/3) < 10^a / (600:ℝ)^l := by
  have hT0 : 0 < T := by linarith
  have ha' : (a:ℝ) ≤ 4 := by exact_mod_cast ha
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have ht : T ≤ 10 * Real.exp ((T-39/4)/10) := by
    linarith [Real.add_one_le_exp ((T-39/4)/10)]
  have he : a*((T-39/4)/10) + (-2*l*T/3) ≤ l*(-13/2) := by
    nlinarith [mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hT),
      mul_le_mul_of_nonneg_right hl' (sub_nonneg.mpr hT)]
  calc
    _ ≤ (10 * Real.exp ((T-39/4)/10))^a * Real.exp (-2*l*T/3) := by gcongr
    _ = 10^a * Real.exp (a*((T-39/4)/10) + (-2*l*T/3)) := by
      rw [mul_pow, Real.exp_add, Real.exp_nat_mul, mul_assoc]
    _ ≤ 10^a * Real.exp (l*(-13/2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = 10^a / (Real.exp (13/2))^l := by
      rw [Real.exp_nat_mul, neg_div, Real.exp_neg, inv_pow]
      simp only [div_eq_mul_inv]
    _ < _ := by
      have hl0 : l ≠ 0 := by omega
      gcongr
      exact exp_lower

/-- Uniform lower bound for the contribution of the shortest lifts. -/
theorem shortest_lower (P T : ℝ) (hp : 108/5 ≤ P) (ht : 39/4 ≤ T) :
    9 < 4/27 * ((2*P-36)*T^2 + (216-15*P)*T+30*P-216) := by
  have ha : 0 < 2*T^2-15*T+30 := by nlinarith [sq_nonneg (T-15/4)]
  nlinarith [sq_nonneg (T-39/4),mul_nonneg (sub_nonneg.mpr hp) ha.le]

/-- Majorants after extracting the first shell. -/
theorem small_tail_constants :
    (50:ℝ)*10/600 < 1 ∧ (60:ℝ)*10^3/600^2 < 1 ∧
    (3:ℝ)*210*10^4*(8/3)^5/600^3 < 4 ∧ (6/5:ℝ)^7/600 < 1/100 ∧
    (27:ℝ)*210*10^4*(10/3)^7/600^4 * (100/99) < 3 := by norm_num

/-- Polynomial and geometric bounds for the character expansion. -/
theorem spectral_bounds (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 39/50) :
    3 < 24 - 72*q^5 ∧
    0 < 1 - q^4 - 2/3*q^7 ∧
    9*q^40*(2592+4096*q^5+800*q^8+4050*q^9+7200*q^16+2500*q^29) < 2 ∧
    4/3*(32*q^21+36*q^32) < 1/4 := by
  refine ⟨?_,?_,?_,?_⟩
  · have h : 72*q^5 ≤ 72*(39/50:ℝ)^5 := by gcongr
    norm_num at h
    linarith
  · have h : q^4 + 2/3*q^7 ≤ (39/50:ℝ)^4 + 2/3*(39/50:ℝ)^7 := by gcongr
    norm_num at h
    linarith
  · apply lt_of_le_of_lt (b := 9*(39/50:ℝ)^40*(2592+4096*(39/50:ℝ)^5+
        800*(39/50:ℝ)^8+4050*(39/50:ℝ)^9+7200*(39/50:ℝ)^16+2500*(39/50:ℝ)^29))
    · gcongr
    · norm_num
  · apply lt_of_le_of_lt (b := 4/3*(32*(39/50:ℝ)^21+36*(39/50:ℝ)^32))
    · gcongr
    · norm_num

end HeatKernel.Bounds

#print axioms HeatKernel.Bounds.amplitude_sign
#print axioms HeatKernel.Bounds.constants
#print axioms HeatKernel.Bounds.exp_lower
#print axioms HeatKernel.Bounds.q_upper
#print axioms HeatKernel.Bounds.gaussian_bound
#print axioms HeatKernel.Bounds.shortest_lower
#print axioms HeatKernel.Bounds.small_tail_constants
#print axioms HeatKernel.Bounds.spectral_bounds
