/-
The tangent connection has zero torsion with respect to Mathlib's manifold Lie bracket.
-/
import PolarHeat.BundledConnection
import PolarHeat.ChartedBracket
import PolarHeat.KoszulSymmetry
import PolarHeat.LaplacianTrace
import PolarHeat.RiemannNormal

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

omit [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem positive_near (p : X) : ∀ᶠ z in 𝓝 (chartAt E p p), Positive (chartForm p z) := by
  filter_upwards [(chartAt E p).open_target.mem_nhds
    ((chartAt E p).map_source (mem_chart_source E p))] with y hy
  exact positive_chart hy

theorem torsion : (cov E X).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro Y Z p _ _
  rw [cov_apply,cov_apply,bracket,symbols_symmetric (tensor_at E p) (positive_near p)]
  exact add_sub_add_right_eq_sub ..

end Levi
end
end PolarHeat.Riemann
