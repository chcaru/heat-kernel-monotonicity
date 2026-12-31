/-
A twice continuously differentiable tangent section is differentiable near the base point.
-/
import PolarHeat.FieldDescent

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

theorem nearby (h : TwiceAt Y p) : ∀ᶠ q in 𝓝 p, FieldAt Y q := by
  have hc := (chartAt E p).continuousAt (mem_chart_source E p)
  filter_upwards [descent Y p,hc ((twice h).eventually (by decide))] with q hq hh
  change ContDiffAt ℝ 2 (coord p Y) (chartAt E p q) at hh
  exact hq (hh.differentiableAt (by decide))

theorem ascend (h : DifferentiableAt ℝ (coord p Y) (chartAt E p p)) : FieldAt Y p :=
  (descent Y p).self_of_nhds h

end Levi
end
end PolarHeat.Riemann
