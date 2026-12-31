/-
Coordinate expression for covariant differentiation on a neighborhood.
-/
import PolarHeat.LocalConnectionFormula
import PolarHeat.NearbyField
import PolarHeat.CoordinateNabla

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

theorem IsLevi.germ (hc : IsLevi C) (hy : TwiceAt Y p)
    (U : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    coord p (fun t => C Y t (U t)) =ᶠ[𝓝 (chartAt E p p)]
      nabla (chartForm p) (coord p U) (coord p Y) := by
  let D := chartAt E p
  have ht := D.map_source (mem_chart_source E p)
  have hs := D.continuousAt_symm ht
  rw [ContinuousAt,D.left_inv (mem_chart_source E p)] at hs
  filter_upwards [D.open_target.mem_nhds ht,hs.eventually (nearby hy)] with z hz h
  exact hc.coord_cov hz h U

omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem regular_form (p : X) :
    ∀ᶠ y in 𝓝 (chartAt E p p), ContDiffAt ℝ ∞ (chartForm p) y ∧ Positive (chartForm p y) := by
  let D := chartAt E p
  filter_upwards [D.open_target.mem_nhds (D.map_source (mem_chart_source E p))] with z hz
  exact ⟨(chartForm_smooth p).contDiffAt (D.open_target.mem_nhds hz),positive_chart hz⟩

end Levi
end
end PolarHeat.Riemann
