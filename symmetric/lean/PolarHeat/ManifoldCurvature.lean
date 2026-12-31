/-
The curvature tensor at an arbitrary point in the centered manifold chart, and its transformation law for every regular parametrization.
-/
import PolarHeat.ParameterCurvature

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)

variable (E) in
def curvatureAt (x : X) (u v w : TangentSpace 𝓘(ℝ,E) x) : TangentSpace 𝓘(ℝ,E) x :=
  Tensor.curvature (T:=E) (chartForm (E:=E) x) (chartAt E x x) u v w

namespace Parameters

include s

theorem Regular.curvature (hi : Regular E φ a) (u v w : T) :
    mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a (Tensor.curvature (T:=T) (induced E φ) a u v w) =
    curvatureAt E (φ a) (mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a u) (mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a v)
      (mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a w) := by
  have hx := mem_chart_source E (φ a)
  let C := chartAt E (φ a)
  have hc : ∀ᶠ y in 𝓝 (localMap E φ (φ a) a), ContDiffAt ℝ ∞ (chartForm (φ a)) y ∧
      Positive (chartForm (φ a) y) := by
    filter_upwards [C.open_target.mem_nhds (C.map_source hx)] with y hy
    exact ⟨(chartForm_smooth _).contDiffAt (C.open_target.mem_nhds hy),positive_chart hy⟩
  have he := Tensor.curvature_change (g:=induced E φ) (φ:=localMap E φ (φ a))
    (h:=chartForm (E:=E) (φ a)) (x:=a) (induced_smooth s).contDiffAt hc
    (smooth s hx) (hi.pull_near s) u v w
  rw [differential s,differential s,differential s,differential s] at he
  exact he

end Parameters
end
end PolarHeat.Riemann
