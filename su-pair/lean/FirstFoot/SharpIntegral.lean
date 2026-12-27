/-
Integrate the signed mixed derivative by positivity on the first segment.
-/
import FirstFoot.SharpModel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

open MeasureTheory Set

variable {m : ℕ} {y : ℝ}

theorem slope_atTop (hm : 0 < m) (hy : 0 < y) (hu : y < 1) :
    Tendsto (Mixed.slope m y) atTop (𝓝 (-totalDeficit m y)) := by
  cases m with
  | zero => omega
  | succ d => exact slope_limit d hy hu

theorem strict_end {f : ℝ → ℝ} {a t : ℝ} (hf : StrictAntiOn f (Ioi 0))
    (hl : Tendsto f atTop (𝓝 a)) (ht : 0 < t) : a < f t := by
  have hu : 0 < t+1 := by linarith
  refine lt_of_le_of_lt ?_ (hf ht hu (lt_add_one _))
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop (t+1)] with s hs
  exact (hf hu (hu.trans hs) hs).le

theorem integral_from_limits {F₀ H : ℝ → ℝ} {Q : ℝ}
    (h0' : Tendsto F₀ (𝓝[>] (0:ℝ)) (𝓝 0)) (htop : Tendsto F₀ atTop (𝓝 (-Q)))
    (hd : ∀ t, 0 < t → HasDerivAt F₀ (-2*H t) t)
    (hp : ∀ t, 0 < t → 0 ≤ H t) :
    IntegrableOn H (Ioi 0) ∧ 2 * (∫ t in Ioi (0:ℝ), H t) = Q := by
  let F := fun t : ℝ => if 0 < t then -(F₀ t)/2 else 0
  have hf (t : ℝ) (ht : 0 < t) : F t = -(F₀ t)/2 := if_pos ht
  have h0 : F 0 = 0 := if_neg (lt_irrefl _)
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    rw [ContinuousWithinAt,h0]
    have ha := h0'.neg.div_const 2
    rw [neg_zero,zero_div] at ha
    apply ha.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hf t ht).symm
  have hv (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt F (H t) t := by
    have hh := (hd t ht).neg.div_const 2
    rw [show -(-2*H t)/2 = H t by ring] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (mem_Ioi.mp ht)] with u hu'
    exact hf u hu'
  have hl : Tendsto F atTop (𝓝 (Q/2)) := by
    have hh := htop.neg.div_const 2
    rw [neg_neg] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (hf t ht).symm
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hv hp hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hv hp hl,h0]
  ring

theorem integral (hm : 0 < m) (hy : 0 < y) (hu : y < 1) {H : ℝ → ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt (Mixed.slope m y) (-2*H t) t)
    (hp : ∀ t, 0 < t → 0 ≤ H t) :
    IntegrableOn H (Ioi 0) ∧ 2 * (∫ t in Ioi (0:ℝ), H t) = totalDeficit m y :=
  integral_from_limits (SlopeLimit.corrected_limit hm hy hu) (slope_atTop hm hy hu) hd hp

end Sharp

end
end HeatKernel.FirstFoot
