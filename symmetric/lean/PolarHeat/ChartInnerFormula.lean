/-
The tensor in a chart computes the inner product of arbitrary tangent fields, at all chart points.
-/
import PolarHeat.RecoverChartedField
import PolarHeat.ChartForm

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

omit [FiniteDimensional ℝ E] in
theorem field_inner (hz : z ∈ (chartAt E p).target)
    (Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    chartForm p z (coord p Y z) (coord p Z z) = inChart E (fun x => ⟪Y x,Z x⟫) p z := by
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm z
  change ⟪D (coord (E:=E) p Y z),D (coord (E:=E) p Z z)⟫ = _
  unfold D
  rw [recover hz,recover hz]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem center_inner (p : X) (u v : TangentSpace 𝓘(ℝ,E) p) :
    chartForm p (chartAt E p p) u v = ⟪u,v⟫ := by
  simp only [chartForm_eq,metric,inverse_chart_differential]
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  rfl

end Levi
end
end PolarHeat.Riemann
