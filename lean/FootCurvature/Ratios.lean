/-
Recover a moving zero from fixed-ratio sign tests on both sides.
No differentiability of the zero as a function of displacement is assumed.
-/
import FootCurvature.Pattern

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}
variable {a b v : ℝ}
variable {c δ : ℝ} {F G : ℝ → ℝ}

theorem root_ratio {z : ℝ → ℝ} (hc : 0 < c)
    (h₁ : ∀ w, 0 < w → w < c → ∀ᶠ u in 𝓝[>] (0:ℝ), w*u < z u)
    (h₂ : ∀ w, 0 < w → c < w → ∀ᶠ u in 𝓝[>] (0:ℝ), z u < w*u) :
    Tendsto (fun u => z u / u) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨w,hw,hw'⟩ := exists_between (max_lt hx hc)
    obtain ⟨hx',hp⟩ := max_lt_iff.mp hw
    filter_upwards [self_mem_nhdsWithin,h₁ w hp hw'] with u hu h
    exact hx'.trans ((lt_div_iff₀ hu).mpr h)
  intro w hw
  filter_upwards [self_mem_nhdsWithin,h₂ w (hc.trans hw) hw] with u hu h
  exact (div_lt_iff₀ hu).mpr h

theorem small (hw : 0 < w) (hd : 0 < δ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ w*u ∈ Set.Ioc (0:ℝ) δ := by
  have h := (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds).const_mul w
  rw [mul_zero] at h
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hd)] with u hu hh
  exact ⟨hu,mul_pos hw hu,le_of_lt hh⟩

end
end HeatKernel.FirstFoot.FootCurvature
