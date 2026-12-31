/-
Coordinate expression of a vector field via the Mathlib pullback, and its value at the chart center.
-/
import PolarHeat.ChartDifferential
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
def coord (p : X) (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) : E → E :=
  mpullback 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm Y

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem at_center (p : X) (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    coord p Y (chartAt E p p) = Y p := by
  unfold coord
  rw [mpullback_apply,inverse_chart_differential]
  change (ContinuousLinearMap.id ℝ E).inverse (Y ((chartAt E p).symm (chartAt E p p))) = _
  rw [ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply,(chartAt E p).left_inv (mem_chart_source E p)]

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem inv_chart (p : X) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p p)).IsInvertible := by
  rw [inverse_chart_differential]
  exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩

end Levi
end
end PolarHeat.Riemann
