/-
Two covariant derivatives in arbitrary directions in the chart at the evaluation point.
-/
import PolarHeat.DerivativeSection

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

theorem IsLevi.iterated (hc : IsLevi C) (hy : FieldAt Y p)
    (hz : TwiceAt Z p) (U : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    C (fun t => C Z t (Y t)) p (U p) =
      (nabla (chartForm p) (coord p U) (nabla (chartForm p) (coord p Y) (coord p Z))
        (chartAt E p p) : E) := by
  rw [hc.value (hc.derivative hz hy) U]
  have he := hc.germ hz Y
  rw [nabla,he.fderiv_eq,he.self_of_nhds]
  rfl

omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem IsLevi.on_bracket (hc : IsLevi C) (hz : TwiceAt Z p)
    (U Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    C Z p (mlieBracket 𝓘(ℝ,E) U Y p) =
      (nabla (chartForm p) (fun y => fderiv ℝ (coord p Y) y (coord p U y) -
        fderiv ℝ (coord p U) y (coord p Y y)) (coord p Z) (chartAt E p p) : E) := by
  rw [hc.unique (nearby hz).self_of_nhds,cov_apply,bracket,nabla,at_center,at_center,at_center]
  rfl

end Levi
end
end PolarHeat.Riemann
