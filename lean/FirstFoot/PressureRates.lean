/-
Consequences of the future force estimate for the extremal gaps and other spans.
-/
import FirstFoot.PressureFuture

open Finset Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

namespace Bound

variable {T a r b s M n : ℝ} {V F d D : ℝ → ℝ}
    (H : Bound T a r b s M V F d D) (hn : 0 < n) (hs : 2/n ≤ s)
    (hm : M - V T ≤ n/4)

include H hn hs

theorem spread (hr : r ≤ 2/n) :
    2*n*(pressure a-pressure b) ≤ M - V T := by
  have hm := sub_nonneg.mpr (H.terminal T le_rfl)
  have hp := pos H.b_pos
  have h : n*r/2 ≤ 1 := by linarith only [(le_div_iff₀ hn).mp hr]
  have h' := mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ M-V T+2*n*pressure b)
  linarith only [H.normalized hn hs,h']

include hm

theorem spread_eighth (hr : r ≤ 2/n) :
    pressure a-pressure b ≤ 1/8 := by
  apply le_of_mul_le_mul_left _ hn
  linarith only [H.spread hn hs hr,hm]

theorem rate : pressure a ≤ (pressure b+1/8)*(n*r/2) := by
  have hr := H.speed
  apply le_of_mul_le_mul_left _ hn
  linarith only [H.normalized hn hs, mul_le_mul_of_nonneg_right hm (mul_pos hn hr).le]

theorem relative {x : ℝ} (hx : 0 < x) (he : pressure x-pressure b ≤ 1/8) (hab : a ≤ b) :
    8*pressure x*(1-n*r/2) ≤ 1 := by
  by_cases h : 0 ≤ 1-n*r/2
  · have hh : pressure x ≤ pressure b+1/8 := by linarith only [he]
    linarith only [H.rate hn hs hm,anti H.a_pos H.b_pos hab,
      mul_le_mul_of_nonneg_right hh h]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (pos hx).le (le_of_not_ge h)]

theorem cosh_rate (hab : a ≤ b) : 8/n ≤ (3+cosh a)*r := by
  have hr := H.speed
  have hp := pos H.a_pos
  rw [div_le_iff₀ hn]
  apply le_of_mul_le_mul_left _ hp
  have h : pressure a ≤ (pressure a+1/8)*(n*r/2) :=
    (H.rate hn hs hm).trans (mul_le_mul_of_nonneg_right
      (add_le_add (anti H.a_pos H.b_pos hab) le_rfl) (by positivity))
  linarith only [h,congrArg (fun v : ℝ => v*n*r) (cosh_form H.a_pos)]

end Bound

end Pressure

end
end HeatKernel.FirstFoot
