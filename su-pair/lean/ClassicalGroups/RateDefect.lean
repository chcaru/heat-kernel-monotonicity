/-
A summable bound for the defect of the geometric approximation to the recurrence.
-/
import ClassicalGroups.ProfileError

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def defect (m : ℕ) (T z : ℝ) (q : ℕ) :=
  row (m+q) m T - rate z^q * ell m T

theorem defect_eq (w : Scale m T z) (q : ℕ) :
    ((m:ℝ)+q+2)*defect m T z (q+2) =
      (2*T+q+1)*defect m T z (q+1) - 2*T*defect m T z q +
        ((q+1)-(q+2)*rate z)*(rate z^(q+1)*ell m T) := by
  rw [defect,defect,defect,pow_add (rate z) q 2,pow_succ _ q]
  have ha := advance w q
  rw [w.eq] at ha ⊢
  linear_combination ha - m*rate z^q*ell m T*rate_eq w

theorem absorb (q : ℕ) : ((q:ℝ)+2)*12^q ≤ 2*24^q := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [pow_succ,pow_succ]
    push_cast
    linarith [show 0 ≤ ((q:ℝ)+1)*12^q by positivity]

theorem defect_cost (w : Scale m T z) (q : ℕ) :
    |((q+1)-(q+2)*rate z)*(rate z^(q+1)*ell m T)| ≤
      288 * 24^q * ell m T := by
  have hp := ell_pos w
  obtain ⟨hl,hu⟩ := w.rate_bounds
  have hh : |((q:ℝ)+1)-(q+2)*rate z| ≤ (q+2)*12 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul,abs_of_pos (show 0 < rate z^(q+1)*ell m T by positivity)]
  have hi := pow_le_pow_left₀ hl.le hu q
  rw [pow_succ]
  refine (mul_le_mul hh (mul_le_mul_of_nonneg_right
    (mul_le_mul hi hu hl.le (by positivity)) hp.le) (by positivity) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (absorb q) hp.le]
end
end HeatKernel.FirstFoot.Layer
