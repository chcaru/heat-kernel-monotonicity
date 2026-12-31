/-
Regularity of the derivative section and its value at the chart center.
-/
import PolarHeat.ConnectionGerm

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

variable {C : Connection E X} {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}

theorem IsLevi.derivative (hc : IsLevi C) (hy : TwiceAt Y p) (hu : FieldAt U p) :
    FieldAt (fun t => C Y t (U t)) p := by
  apply ascend
  exact (nabla_derivative (regular_form p) (diff hu) (twice hy)).1.congr_of_eventuallyEq (hc.germ hy U)

omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem IsLevi.value (hc : IsLevi C) (hy : FieldAt Y p)
    (V : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    C Y p (V p) = (nabla (chartForm p) (coord p V) (coord p Y) (chartAt E p p) : E) := by
  rw [hc.unique hy,cov_apply,nabla,at_center,at_center]
  rfl

end Levi
end
end PolarHeat.Riemann
