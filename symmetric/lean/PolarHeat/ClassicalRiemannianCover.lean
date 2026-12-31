/-
Surjectivity, the topological covering property and an isometric differential imply the full smooth and local metric covering properties.
-/
import PolarHeat.TangentLiftSmoothness

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace CoverCriterion

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {p : Y → X} (a : TangentIsometry E p)
variable [IsRiemannianManifold 𝓘(ℝ,E) X] [IsRiemannianManifold 𝓘(ℝ,E) Y]
include a

theorem covering (h : IsCoveringMap p) (ho : Function.Surjective p) : SmoothCover E p := by
  let f := h.isLocalHomeomorph
  refine ⟨⟨ho,h,fun y => a.local_metric f y ?_⟩,a,fun hc hs => lift a hc hs⟩
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffAt.of_le _ (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  apply lift a ((f.localInverseAt y).continuousAt hx)
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [(f.localInverseAt y).open_source.mem_nhds hx] with z hz
  exact f.apply_localInverseAt_of_mem hz

end CoverCriterion

end
end PolarHeat.Riemann
