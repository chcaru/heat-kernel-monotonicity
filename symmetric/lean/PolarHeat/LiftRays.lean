/-
Local metric equality lifts the geodesic condition at every parameter value.
-/
import PolarHeat.UniformCover

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace LocalCover

open Set Metric
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : Y → X}
    (c : LocalCover p)
include c

theorem ray {u : ℝ} {γ : ℝ → Y} (hc : Continuous γ) (hg : Geodesic u (p ∘ γ)) :
    Geodesic u γ := by
  intro t
  obtain ⟨r,hr,he⟩ := hg t
  obtain ⟨d,hd,hs⟩ := c.2.2 (γ t)
  obtain ⟨δ,hδ,ha⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds t hr)
      (hc.continuousAt.preimage_mem_nhds (ball_mem_nhds (γ t) hd)))
  refine ⟨δ,hδ,fun s hs' w hw => ?_⟩
  exact (hs _ (ha hs').2 _ (ha hw).2).symm.trans (he _ (ha hs').1 _ (ha hw).1)
end LocalCover
end
end PolarHeat.Riemann
