/-
The inner product differentiates by the two covariant derivatives in every tangent direction.
-/
import PolarHeat.TorsionFree
import PolarHeat.KoszulFields
import PolarHeat.ChartInnerFormula
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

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

theorem derivative_inner (hY : FieldAt Y p) (hZ : FieldAt Z p)
    (u : TangentSpace 𝓘(ℝ,E) p) :
    mvfderiv 𝓘(ℝ,E) (fun y => ⟪Y y,Z y⟫) p u =
      ⟪cov E X Y p u,Z p⟫ + ⟪Y p,cov E X Z p u⟫ := by
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun y => ⟪Y y,Z y⟫) p :=
    MDifferentiableAt.inner_bundle (b:=id) (E:=TangentSpace 𝓘(ℝ,E) (M:=X))
      (F:=E) (IB:=𝓘(ℝ,E)) (v:=Y) (w:=Z) hY hZ
  have he : (fun z => chartForm p z (coord p Y z) (coord p Z z)) =ᶠ[𝓝 (chartAt E p p)]
      inChart E (fun y => ⟪Y y,Z y⟫) p := by
    filter_upwards [(chartAt E p).open_target.mem_nhds
      ((chartAt E p).map_source (mem_chart_source E p))] with z hz
    exact field_inner hz Y Z
  have ht := field_metric (tensor_at E p) (positive_near p) (diff hY) (diff hZ) u
  rw [he.fderiv_eq,(scalar hd).2,at_center,at_center] at ht
  rw [← center_inner p,← center_inner p,cov_apply,cov_apply]
  exact ht

end Levi
end
end PolarHeat.Riemann
