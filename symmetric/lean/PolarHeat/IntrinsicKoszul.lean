/-
Koszul identity for arbitrary differentiable tangent fields and any torsion-free metric connection.
-/
import PolarHeat.LeviConditions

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

theorem IsLevi.koszul (hc : IsLevi C) {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}
    (hu : FieldAt U p) (hy : FieldAt Y p) (hz : FieldAt Z p) :
    2 * ⟪C Y p (U p),Z p⟫ =
      mvfderiv 𝓘(ℝ,E) (fun y => ⟪Y y,Z y⟫) p (U p) +
      mvfderiv 𝓘(ℝ,E) (fun y => ⟪U y,Z y⟫) p (Y p) -
      mvfderiv 𝓘(ℝ,E) (fun y => ⟪U y,Y y⟫) p (Z p) +
      ⟪mlieBracket 𝓘(ℝ,E) U Y p,Z p⟫ - ⟪mlieBracket 𝓘(ℝ,E) U Z p,Y p⟫ -
      ⟪mlieBracket 𝓘(ℝ,E) Y Z p,U p⟫ := by
  rw [hc.product hu hy hz,hc.product hy hu hz,hc.product hz hu hy,
    ← hc.commutator hu hy,← hc.commutator hu hz,← hc.commutator hy hz,
    inner_sub_left,inner_sub_left,inner_sub_left,
    real_inner_comm (C Z p (U p)) (Y p),real_inner_comm (C Z p (Y p)) (U p),
    real_inner_comm (C Y p (Z p)) (U p)]
  ring

end Levi
end
end PolarHeat.Riemann
