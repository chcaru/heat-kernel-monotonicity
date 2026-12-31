/-
Remove the constant from the derivative tests while keeping the segment and the time threshold.
-/
import PolarHeat.VolumeOrders

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology unitInterval

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Affine

variable {o : X} {u : ℝ → X → ℝ} {P : Prop} {c : ℝ}

omit [FiniteDimensional ℝ E] in
theorem Fixed.unscaled (hc : 0 < c) (h : Fixed E o (fun t x => c * u t x)) :
    Fixed E o u := by
  obtain ⟨γ,ho,hγ,he,T,hT,h⟩ := h
  refine ⟨γ,ho,hγ,he,T,hT,?_⟩
  intro t ht
  filter_upwards [h t ht] with v hv
  exact unscale hc hv

theorem BadArc.unscaled (hc : 0 < c) {t : ℝ} (h : BadArc E o (fun t x => c * u t x) t) :
    BadArc E o u t := by
  obtain ⟨γ,ho,hγ,he,a,b,ha,hb,h₁,h⟩ := h
  exact ⟨γ,ho,hγ,he,a,b,ha,hb,h₁,fun v hv => unscale hc (h v hv)⟩

end Affine
end
end PolarHeat.Riemann
