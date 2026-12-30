/-
The intrinsic extended distance is a metric on a connected Riemannian manifold.
-/
import PolarHeat.SymmetricManifold

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Set Metric
open scoped ENNReal

theorem edist_finite {Z : Type} [EMetricSpace Z] [PreconnectedSpace Z] (x y : Z) :
    edist x y ≠ ⊤ := by
  have h : IsClopen (eball y ⊤) := ⟨isClosed_eball_top,isOpen_eball⟩
  have he := h.eq_univ ⟨y,mem_eball_self (by simp)⟩
  exact (show edist x y < ⊤ from mem_eball.mp (show x ∈ eball y ⊤ by rw [he];trivial)).ne

variable (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)] [IsManifold 𝓘(ℝ,E) 1 Y]
    [IsContinuousRiemannianBundle E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [T3Space Y] [PreconnectedSpace Y]

abbrev pathMetric : MetricSpace Y := by
  letI := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,E) Y
  exact EMetricSpace.toMetricSpace edist_finite

theorem pathMetric_agrees : letI := pathMetric E Y
    IsRiemannianManifold 𝓘(ℝ,E) Y := by
  letI := pathMetric E Y
  exact ⟨fun _ _ => rfl⟩
end
end PolarHeat.Riemann
