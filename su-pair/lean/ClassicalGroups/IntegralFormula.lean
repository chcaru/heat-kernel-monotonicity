/-
Evaluation of the certified integer coefficients over the reals.
-/
import ClassicalGroups.WordTest
import ClassicalGroups.ThroughFourteen

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

theorem unit_eq (hq : q ≤ 16) (hi : i ≤ q) :
    (unit q i:ℝ) = den q * (2:ℝ)^i / i.factorial := by
  have h := all_true.mp units_valid q (by omega)
  rw [Bool.and_eq_true] at h
  have he := all_true.mp h.2 i (by omega)
  rw [eq_div_iff (by positivity)]
  exact_mod_cast of_decide_eq_true he

theorem entry_eq (hq : q ≤ 16) (k : ℤ) (T : ℝ) :
    ∑ i ∈ range (q+1), (entry q r k i:ℝ)*T^(q-i) = den q * B q r (k:ℝ) T := by
  rw [B,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [entry,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,unit_eq hq (Nat.sub_le _ _)]
  rw [show -2*T*(k:ℝ) = (-(k:ℝ))*2*T by ring,mul_pow,mul_pow]
  ring
end
end HeatKernel.FirstFoot.CentralCheck
