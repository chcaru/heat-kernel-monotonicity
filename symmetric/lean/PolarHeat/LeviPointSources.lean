/-
Equivalent single-source problem with the probability Riemannian volume and the Hessian trace for the conventional connection.
-/
import PolarHeat.LeviHeatEquation
import PolarHeat.SingleSourceClaim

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

variable {C : Connection E X}

open MeasureTheory

variable (o : X) (P : (ℝ → X → ℝ) → Prop)

theorem sources : ForSource E o P ↔
    letI : MeasurableSpace X := borel X
    (∃ (C : Connection E X) (μ : Measure X) (u : ℝ → X → ℝ),
      IsLevi C ∧ ProbabilityVolume E μ ∧ PointHeat C μ o u) ∧
    (∀ (C : Connection E X) (μ : Measure X) (u : ℝ → X → ℝ),
      IsLevi C → ProbabilityVolume E μ → PointHeat C μ o u → P u) := by
  letI := borel X
  constructor
  · rintro ⟨⟨μ,u,hμ,hu⟩,h⟩
    exact ⟨⟨cov E X,μ,u,exists_levi,hμ,exists_levi.point_heat.mpr hu⟩,
      fun C ν v hC hv hk => h ν v hv (hC.point_heat.mp hk)⟩
  rintro ⟨⟨C,μ,u,hC,hμ,hu⟩,h⟩
  exact ⟨⟨μ,u,hμ,hC.point_heat.mp hu⟩,
    fun ν v hv hk => h (cov E X) ν v exists_levi hv (exists_levi.point_heat.mpr hk)⟩

end Levi
end
end PolarHeat.Riemann
