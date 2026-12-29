/-
The derivative of a distance isometry preserves the Riemannian inner product.
-/
import PolarHeat.IsometryCoordinates
import PolarHeat.MixedDistance
import PolarHeat.ChartDifferential

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

namespace Change

variable (E F) (e : X ≃ᵢ Y) (x : X)


lemma slope (v : E) :
    slopeAt x v =ᶠ[𝓝 (chartAt E x x)]
      (slopeAt (e x) (fderiv ℝ (coord E F e x) (chartAt E x x) v)) ∘ coord E F e x := by
  let a := chartAt E x x
  let b := chartAt F (e x) (e x)
  let P := coord E F e x
  have hc : P a = b := center E F e x
  have hd := ((smooth E F e x).differentiableAt (by simp)).hasFDerivAt
  have ht : Tendsto (fun z => (P a,P z)) (𝓝 a) (𝓝 (b,b)) := by
    rw [← hc]
    exact tendsto_const_nhds.prodMk_nhds hd.continuousAt.tendsto
  have hs : Tendsto (fun z => (a,z)) (𝓝 a) (𝓝 (a,a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (halfSquare_smooth (e x)),hs.eventually (halfSquare_smooth x),
    lift E F e x] with z hy hx hz
  have he : (fun t => halfSquare x (t,z)) =ᶠ[𝓝 a]
      fun t => halfSquare (e x) (P t,P z) := by
    filter_upwards [lift E F e x] with t ht'
    simp only [halfSquare,P,hz,ht',e.dist_eq]
  have h1 : HasFDerivAt (fun t => (t,z)) (ContinuousLinearMap.inl ℝ E E) a :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have h2 := hd.prodMk (hasFDerivAt_const (P z) a)
  have h3 := ((hx.differentiableAt (by simp)).hasFDerivAt.comp a h1)
  have h4 := ((hy.differentiableAt (by simp)).hasFDerivAt.comp a h2)
  have hw := DFunLike.congr_fun (h3.unique (h4.congr_of_eventuallyEq he)) v
  change fderiv ℝ (halfSquare x) (a,z) (v,0) =
    fderiv ℝ (halfSquare (e x)) (P a,P z) (fderiv ℝ P a v,0) at hw
  rw [hc] at hw
  exact hw

theorem metric_center (v w : E) :
    chartForm (e x) (chartAt F (e x) (e x))
      (fderiv ℝ (coord E F e x) (chartAt E x x) v)
      (fderiv ℝ (coord E F e x) (chartAt E x x) w) =
      chartForm x (chartAt E x x) v w := by
  have hd := ((smooth E F e x).differentiableAt (by simp)).hasFDerivAt
  have h := mixed_distance (e x) (fderiv ℝ (coord E F e x) (chartAt E x x) v)
  rw [← center E F e x] at h
  have he := ((h.comp _ hd).congr_of_eventuallyEq (slope E F e x v)).unique (mixed_distance x v)
  have he' := DFunLike.congr_fun he w
  rw [center] at he'
  exact neg_injective he'


theorem differential (v w : TangentSpace 𝓘(ℝ,E) x) :
    ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x v,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x w⟫ = ⟪v,w⟫ := by
  have he := metric_center E F e x v w
  rw [chartForm_eq,chartForm_eq,metric,metric,inverse_chart_differential,inverse_chart_differential,
    (chartAt F (e x)).left_inv (mem_chart_source F _),
    (chartAt E x).left_inv (mem_chart_source E _)] at he
  rw [deriv E F]
  exact he

end Change

end
end PolarHeat.Riemann
