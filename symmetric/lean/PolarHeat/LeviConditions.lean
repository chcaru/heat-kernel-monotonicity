/-
A Levi-Civita connection is exactly a torsion-free metric-compatible covariant derivative. Verify existence and record the field identities.
-/
import PolarHeat.MetricConnection
import PolarHeat.ConnectionHessian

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

def IsLevi (C : Connection E X) : Prop :=
  C.torsion = 0 ∧
    @CovariantDerivative.IsMetricCompatible E _ _ E _ 𝓘(ℝ,E) X _ _ E _ _ (TangentSpace 𝓘(ℝ,E)) _
    (fun x : X => inferInstanceAs (NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x)))
    (fun x : X => inferInstanceAs (InnerProductSpace ℝ (TangentSpace 𝓘(ℝ,E) x))) _ C _ _ _ _

theorem exists_levi : IsLevi (cov E X) := ⟨torsion,metric⟩

theorem IsLevi.product (hc : IsLevi C) {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}
    (hu : FieldAt U p) (hy : FieldAt Y p) (hz : FieldAt Z p) :
    mvfderiv 𝓘(ℝ,E) (fun y => ⟪Y y,Z y⟫) p (U p) =
      ⟪C Y p (U p),Z p⟫ + ⟪Y p,C Z p (U p)⟫ :=
  (@CovariantDerivative.isMetricCompatible_iff E _ _ E _ 𝓘(ℝ,E) X _ _ E _ _ (TangentSpace 𝓘(ℝ,E)) _
    (fun x : X => inferInstanceAs (NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x)))
    (fun x : X => inferInstanceAs (InnerProductSpace ℝ (TangentSpace 𝓘(ℝ,E) x))) _ C _ _ _ _ _).mp hc.2 hu hy hz

theorem IsLevi.commutator (hc : IsLevi C) (hy : FieldAt Y p) (hz : FieldAt Z p) :
    C Z p (Y p) - C Y p (Z p) = mlieBracket 𝓘(ℝ,E) Y Z p :=
  C.torsion_eq_zero_iff.mp hc.1 hy hz

end Levi
end
end PolarHeat.Riemann
