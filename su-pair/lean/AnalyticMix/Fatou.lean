/-
If nonnegative integrable slices tend pointwise to a nonintegrable
limit, their integrals tend to infinity. We use punctured filters.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open MeasureTheory
open scoped ENNReal

theorem divergent {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {μ : Measure ℝ} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (F i) μ) (hf : AEStronglyMeasurable f μ)
    (hi : ∀ᶠ i in l, Integrable (F i) μ) (hp : ∀ i, 0 ≤ᵐ[μ] F i)
    (hl : ∀ᵐ t ∂μ, Tendsto (fun i => F i t) l (𝓝 (f t)))
    (hn : ¬ Integrable f μ) : Tendsto (fun i => ∫ t, F i t ∂μ) l atTop := by
  have hu : (∫⁻ t, ‖f t‖ₑ ∂μ) = ⊤ := by
    by_contra hh
    exact hn ⟨hf,lt_top_iff_ne_top.mpr hh⟩
  have hx := lintegral_liminf_le' (u := l) (f := fun i t => ‖F i t‖ₑ)
    (fun i => (hm i).aemeasurable.enorm)
  have he : (∫⁻ t, ‖f t‖ₑ ∂μ) = ∫⁻ t, liminf (fun i => ‖F i t‖ₑ) l ∂μ :=
    lintegral_congr_ae (hl.mono fun _ h => h.enorm.liminf_eq.symm)
  rw [← he,hu] at hx
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [hi,eventually_lt_of_lt_liminf
    ((show ENNReal.ofReal B < ⊤ from ENNReal.ofReal_lt_top).trans_le hx)] with i hii hh
  rw [← ofReal_integral_norm_eq_lintegral_enorm hii,
    integral_congr_ae ((hp i).mono fun t ht =>
      show ‖F i t‖ = F i t by rw [Real.norm_eq_abs,abs_of_nonneg ht])] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hp i))).mp hh.le

end
end HeatKernel.FirstFoot.AnalyticMix
