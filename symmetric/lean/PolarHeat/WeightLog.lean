/-
Exact log-amplitude inequality, including the near cancellation for n = 4.
-/
import PolarHeat.WeightMean

import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma log_reflect {u : ℝ} (ha : 0 < u) (hb : u < 1) :
    logFactor (u-1) - logFactor u = log ((1-u)/u) := by
  have hp : 0 < 1-u := sub_pos.mpr hb
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha)
    ((mul_lt_mul_of_pos_left hb pi_pos).trans_eq (mul_one π))
  rw [logFactor,logFactor,← neg_sub 1 u,mul_neg,sinc_neg,
    sinc_of_ne_zero (mul_pos pi_pos hp).ne',sinc_of_ne_zero (mul_pos pi_pos ha).ne',
    show sin (π * (1-u)) = sin (π*u) by rw [mul_sub,mul_one,sin_pi_sub],
    log_div hs.ne' (mul_pos pi_pos hp).ne',log_div hs.ne' (mul_pos pi_pos ha).ne']
  rw [log_mul pi_pos.ne' hp.ne',log_mul pi_pos.ne' ha.ne',log_div hp.ne' ha.ne']
  ring

lemma rank_gain (hn : 4 ≤ n) :
    ((n:ℝ)-2) * log (((n:ℝ)+1)/(n-1)) < log ((n:ℝ)-1) := by
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hu : 0 < ((n:ℝ)+1)/(n-1) := div_pos (by linarith) hp
  by_cases hb : 9 ≤ n
  · have h₁ := log_le_sub_one_of_pos hu
    have h₂ : ((n:ℝ)-2)*(((n:ℝ)+1)/(n-1)-1) < 2 := by field_simp;linarith
    refine ((mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (n:ℝ)-2)).trans_lt h₂).trans ?_
    rw [lt_log_iff_exp_lt hp,show (2:ℝ) = 1+1 by norm_num,exp_add]
    have h₃ : 9 ≤ (n:ℝ) := by exact_mod_cast hb
    nlinarith [exp_one_lt_d9,exp_pos 1]
  rw [show (n:ℝ)-2 = ↑(n-2) by rw [Nat.cast_sub (by omega)];norm_num,← log_pow]
  exact log_lt_log (pow_pos hu _) (by interval_cases n <;> norm_num)

lemma triangle_gain (hn : 4 ≤ n) :
    0 < (logFactor (1/(n:ℝ)-1) - logFactor (1/(n:ℝ))) +
      ((n:ℝ)-2) * (logFactor ((1+1/(n:ℝ))/2-1) - logFactor ((1+1/(n:ℝ))/2)) := by
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have ha : 0 < 1/(n:ℝ) := one_div_pos.mpr (by linarith)
  have hb : 1/(n:ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [log_reflect ha hb,log_reflect (by linarith) (by linarith),
    show (1-1/(n:ℝ))/(1/(n:ℝ)) = (n:ℝ)-1 by field_simp,
    show (1-(1+1/(n:ℝ))/2)/((1+1/(n:ℝ))/2) = (((n:ℝ)+1)/(n-1))⁻¹ by
      rw [inv_div];field_simp;ring,log_inv]
  linarith [rank_gain hn]
end
end PolarHeat.TypeA
