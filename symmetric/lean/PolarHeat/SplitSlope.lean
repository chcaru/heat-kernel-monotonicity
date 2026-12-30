/-
Algebra for the logarithmic derivative inside the convolution, keeping separate relative and absolute errors.
-/
import PolarHeat.SplitTails

open Filter
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

open Real
namespace Gradient

variable {K D M H U V t L B C R E : ℝ}

variable {p q s t₀ κ ε : ℝ}

set_option maxHeartbeats 400000 in
lemma convolution (ht : 0 < t) (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : |D + L*q/(s*t)| ≤ C * (q+E)) :
    |p * (2*t*D+B*q)| ≤ (2*t*C + |B-2*L/s|)*(p*q) + 2*t*C*(p*E) := by
  have he : 2*t*D+B*q = 2*t*(D + L*q/(s*t)) + (B-2*L/s)*q := by
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp).trans ?_
  rw [abs_mul,abs_mul (B-2*L/s),abs_of_pos (by positivity : 0 < 2*t),abs_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t)) le_rfl) hp).trans_eq ?_
  ring

lemma small (ht : 0 < t) (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hε : 0 < ε)
    (h : |D + L*q/(s*t)| ≤ C * (q+E))
    (hc : 2*t*C ≤ ε/2) (hc' : 2*t*C ≤ 1) (hr : p*E ≤ ε/2*K)
    (hl : |B-2*L/s| ≤ ε/2 ∨ |B-2*L/s| * (p*q) ≤ ε/2*K) :
    |p * (2*t*D+B*q)| ≤ ε * (p*q+K) := by
  have hh := (mul_le_of_le_one_left (mul_nonneg hp he) hc').trans hr
  refine (convolution ht hs hp hq h).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg hp hq)
  rcases hl with hl|hl
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right hl (mul_nonneg hp hq),mul_nonneg hε.le hk]
  linarith only [h₁,hh,hl,mul_nonneg hε.le (mul_nonneg hp hq)]
end Gradient
end
end PolarHeat.Riemann
