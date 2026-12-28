/-
Rescaled entries after tilting the lattice sum.
-/
import ClassicalGroups.FarColumns

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem unit_shift (w : Scale m T z) {k : ℤ} (hk : |k| = 1)
    (ha : a ≤ m) (hr : r ≤ m) (hq : q = 0 ∨ a = m) :
    2^r * |B (a+q) r (k:ℝ) T| * exp ((tilt m-T)*(k:ℝ)^2) ≤
      2^a * (14^q * (m^2 * W m T * exp (1-(k:ℝ)^2))) := by
  have he : 2^r * |row (a+q) r T| ≤ 2^a * ell m T * 14^q := by
    rcases hq with e|e
    · simpa [e,abs_of_pos (row_pos w ha hr)] using reach w ha hr
    rw [e];exact high w q hr
  have hs : (k:ℝ)^2 = 1 := by rw [← sq_abs,show |(k:ℝ)| = 1 by exact_mod_cast hk,one_pow]
  rw [unit_abs _ _ w.pos hk,hs,mul_one,sub_self,exp_zero,mul_one]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  have := w.rank
  rw [tilt,two_mul,sub_eq_add_neg,exp_add,exp_add,exp_log (by positivity : 0 < (m:ℝ)),W]
  ring

theorem every_shift (w : Scale m T z) (hh : tilt m + 1 ≤ m/3)
    {k : ℤ} (hk : k ≠ 0) (ha : a ≤ m) (hr : r ≤ m) (hq : q = 0 ∨ a = m) :
    2^r * |B (a+q) r (k:ℝ) T| * exp ((tilt m-T)*(k:ℝ)^2) ≤
      2^a * (14^q * (m^2 * W m T * exp (1-(k:ℝ)^2))) := by
  by_cases hv : |k| = 1
  · exact unit_shift w hv ha hr hq
  have h1 : 2 ≤ |k| := by
    have h0 := abs_pos.mpr hk
    omega
  have h2 : (2:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast h1
  apply large_shift w hh _ _ ha hr
  nlinarith [sq_abs (k:ℝ)]

def share (m : ℕ) (k : ℤ) := (if k = 0 then (1:ℝ) else 0) + 6/m*exp (-(k:ℝ)^2)
def portion (m : ℕ) (T : ℝ) (k : ℤ) := if k = 0 then 1 else (m:ℝ)^4 * W m T

theorem share_nn (m : ℕ) (k : ℤ) : 0 ≤ share m k := by unfold share;split <;> positivity

theorem portion_nn (w : Scale m T z) (k : ℤ) : 0 ≤ portion m T k := by
  have := W_pos w
  unfold portion;split <;> positivity

theorem portion_le (w : Range m T z) (k : ℤ) : portion m T k ≤ 1 := by
  have := w.rank
  have hh := w.W_small
  rw [le_div_iff₀ (by positivity),mul_comm] at hh
  unfold portion
  split
  · exact le_rfl
  exact hh
end
end HeatKernel.FirstFoot.Layer
