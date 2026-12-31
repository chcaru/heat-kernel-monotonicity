/-
A change to the chart centered at the current point pulls the metric back.
-/
import PolarHeat.FieldTransition
import PolarHeat.ChartLaplacian
import PolarHeat.ConnectionPull

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open Change

omit [IsManifold 𝓘(ℝ,E) ∞ X] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem recenter (hz : z ∈ (chartAt E p).target) :
    z ∈ (overlap E p ((chartAt E p).symm z)).source :=
  in_overlap.mpr ⟨hz,mem_chart_source E _⟩

theorem pull (hz : z ∈ (chartAt E p).target) :
    let y := (chartAt E p).symm z
    Pull (chartForm p) (chartForm y) (overlap E p y) z := by
  let y := (chartAt E p).symm z
  let T := transition E E (IsometryEquiv.refl X) p y
  have hi : z ∈ T.source := in_overlap.mpr ⟨hz,mem_chart_source E y⟩
  have ey : T z = chartAt E y y := rfl
  have hc : Pull (chartForm p) (chartForm y) T z := by
    refine ⟨?_,?_,(regular hi).of_le (by decide),(bijective hi).2,?_,?_⟩
    · exact ((chartForm_smooth p).contDiffAt ((chartAt E p).open_target.mem_nhds hz)).differentiableAt
        (by simp)
    · exact tensor_at E y
    · exact positive_chart ((chartAt E y).map_source (mem_chart_source E _))
    filter_upwards [T.open_source.mem_nhds hi] with w hw using pullback hw
  exact hc

end Levi
end
end PolarHeat.Riemann
