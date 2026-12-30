/-
Metric pullbacks and function germs at every point in a chart overlap.
-/
import PolarHeat.FrameMetric

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Change Geometry.Tensor

set_option maxHeartbeats 450000 in
theorem chart_pull {y : X} {a : E}
    (ha : a ∈ (transition E E (IsometryEquiv.refl X) y p).source) :
    Positive (chartForm y a) ∧
    Pull (chartForm y) (chartForm p) (transition E E (IsometryEquiv.refl X) y p) a ∧
    ContDiffAt ℝ ∞ (chartForm p) (transition E E (IsometryEquiv.refl X) y p a) := by
  let T := transition E E (IsometryEquiv.refl X) y p
  have hm : T a ∈ (chartAt E p).target :=
    (chartAt E p).map_source (in_overlap.mp ha).2
  have h₁ := (chartForm_smooth y).contDiffAt
    ((chartAt E y).open_target.mem_nhds (in_overlap.mp ha).1)
  have h₂ := (chartForm_smooth p).contDiffAt ((chartAt E p).open_target.mem_nhds hm)
  refine ⟨positive_chart (in_overlap.mp ha).1,
    ⟨h₁.differentiableAt (by simp),h₂.differentiableAt (by simp),
    (regular ha).of_le (by decide),(bijective ha).2,positive_chart hm,?_⟩,h₂⟩
  filter_upwards [T.open_source.mem_nhds ha] with w hw using pullback hw
end
end PolarHeat.Riemann
