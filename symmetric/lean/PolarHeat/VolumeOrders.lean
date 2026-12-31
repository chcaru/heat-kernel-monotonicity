/-
The time quantifiers, monotonicity tests and positive derivatives do not depend on the scale of the source.
-/
import PolarHeat.ClassicalBadIntervals

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology unitInterval

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Affine

variable {o : X} {u : ℝ → X → ℝ} {P : Prop} {c : ℝ}

theorem scale_good (hc : 0 < c) (t : ℝ) :
    Good E o (fun t x => c * u t x) t ↔ Good E o u t := by
  simp only [Good,AntitoneOn,Function.comp_apply,mul_le_mul_iff_right₀ hc]

theorem scale_order (hc : 0 < c) :
    Classification E o (fun t x => c * u t x) P ↔ Classification E o u P := by
  simp only [Classification,scale_good hc,StrictAntiOn,Function.comp_apply,mul_lt_mul_iff_right₀ hc]

theorem unscale {f : ℝ → ℝ} {v : ℝ} (hc : 0 < c)
    (h : ∃ d, 0 < d ∧ HasDerivAt (fun t => c * f t) d v) :
    ∃ d, 0 < d ∧ HasDerivAt f d v := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨c⁻¹ * d,mul_pos (inv_pos.mpr hc) hd,?_⟩
  simpa only [inv_mul_cancel_left₀ hc.ne'] using h.const_mul c⁻¹

end Affine
end
end PolarHeat.Riemann
