/-
The invariant curvature of every metric torsion-free connection is exactly the tensor used in the classification.
-/
import PolarHeat.IteratedConnection
import PolarHeat.EuclideanCommutator
import PolarHeat.ManifoldCurvature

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

theorem IsLevi.curvature (hc : IsLevi C) (hu : FieldAt U p) (hy : FieldAt Y p)
    (hz : TwiceAt Z p) :
    C (fun t => C Z t (Y t)) p (U p) - C (fun t => C Z t (U t)) p (Y p) -
      C Z p (mlieBracket 𝓘(ℝ,E) U Y p) = curvatureAt E p (U p) (Y p) (Z p) := by
  have h := Tensor.commutator (regular_form p) (diff hu) (diff hy) (twice hz)
  rw [at_center,at_center,at_center] at h
  rw [hc.iterated hy hz U,hc.iterated hu hz Y,hc.on_bracket hz]
  exact h

end Levi
end
end PolarHeat.Riemann
