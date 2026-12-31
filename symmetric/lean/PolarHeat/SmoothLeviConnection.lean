/-
Mathlib smoothness of the Levi-Civita connection at every finite order and at infinity.
-/
import PolarHeat.ConnectionChartRegular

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

variable {k : ℕ∞ω}

set_option maxHeartbeats 560000 in
theorem IsLevi.smooth (hc : IsLevi C) (hk : k ≤ ∞) :
    CovariantDerivative.ContMDiffCovariantDerivative C k := by
  constructor
  constructor
  intro Y hy
  rw [contMDiffOn_univ] at hy
  rw [contMDiffOn_univ]
  intro p
  rw [contMDiffAt_hom_bundle]
  exact ⟨contMDiffAt_id,hc.components_regular hk (Y:=Y) hy p⟩

end Levi
end
end PolarHeat.Riemann
