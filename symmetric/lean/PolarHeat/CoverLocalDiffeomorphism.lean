/-
A smooth covering with smooth lifts is a local diffeomorphism in Mathlib.
-/
import PolarHeat.SmoothCover
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  {p : Y → X}

theorem SmoothCover.local_diffeomorphism (h : SmoothCover E p) :
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p := by
  intro y
  let g := h.metric.2.1.isLocalHomeomorph
  let k := g.localInverseAt y
  have he : (k.symm : Y → X) = p := g.localInverseAt_symm y
  have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k k.source := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply h.lift (k.continuousAt hx)
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [k.open_source.mem_nhds hx] with z hz
    exact g.apply_localInverseAt_of_mem hz
  have hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k.symm k.target := by
    rw [he]
    exact h.tangent.smooth.contMDiffOn
  exact ⟨⟨k.symm.toPartialEquiv,k.open_target,k.open_source,hp,hs⟩,
    g.self_mem_localInverseAt_target,fun a _ => (congrFun he a).symm⟩

end
end PolarHeat.Riemann
