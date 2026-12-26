/-
The full ordinary-ray sum has a common nonzero limit after division by the sine factor.
-/
import FirstFoot.RotorAmplitude

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t a b y : ℝ}

def massProfile (m : ℕ) (t y : ℝ) := total m t y / sin (π*y)^m

theorem mass_pos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    0 < massProfile m t y :=
  div_pos (total_pos hm ht hy hu) (pow_pos (Mixed.sine hy hu) _)

theorem mass_limit (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → y < 1 →
      Tendsto (fun t => ‖multiplier (m+1) t‖ * massProfile m t y) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨c,hc,he⟩ := leading_sine m
  refine ⟨c,hc,fun y hy hu => ?_⟩
  have h := (determinant_limit (sites m y 1)).norm.div_const (sin (π*y)^m)
  rw [he y hy hu,mul_div_cancel_right₀ _ (pow_ne_zero _ (Mixed.sine hy hu).ne')] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [identify (base_match m y) (Set.mem_Ioi.mp ht),norm_mul,Complex.norm_real]
  change ‖multiplier (m+1) t‖ * ‖total m t y‖ / _ = _
  rw [Real.norm_of_nonneg (total_pos hm ht hy hu).le,massProfile,mul_div_assoc]

theorem mass_ratio (hm : 0 < m) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun t => massProfile m t b / massProfile m t a) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨c,hc,he⟩ := mass_limit hm
  have h := (he b hb hb').div (he a ha ha') hc.ne'
  rw [div_self hc.ne'] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (multiplier_ne _ ht))

end SlopeLimit

end
end HeatKernel.FirstFoot
