/-
The negative mixed derivative of half squared distance on the diagonal recovers the metric.
-/
import PolarHeat.DistanceFirst

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace Normal

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} (H : Normal g x U L)
include H


omit [FiniteDimensional ℝ E] in
lemma vertical (v : E) : (fderiv ℝ L (x,x) (0,v)).2 = v := by
  have hs := H.variation.self_of_nhds (0,v)
  rw [H.base,H.family.initial,show ((1:I):ℝ) = 1 by rfl,one_smul] at hs
  let w := fderiv ℝ L (x,x) (0,v)
  change (w.1,w.1 + w.2) = ((0:E),v) at hs
  have h : w.1 = 0 := congrArg Prod.fst hs
  have h' : w.1 + w.2 = v := congrArg Prod.snd hs
  rwa [h,zero_add] at h'

end Normal
end
end PolarHeat.Geometry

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


def slopeAt (x : X) (v : E) (z : E) :=
  fderiv ℝ (halfSquare x) (chartAt E x x,z) (v,0)

theorem mixed_distance (x : X) (v : E) :
    HasFDerivAt (slopeAt x v) (-chartForm x (chartAt E x x) v) (chartAt E x x) := by
  let a := chartAt E x x
  obtain ⟨U,L,H⟩ := metric_normal (E := E) x
  let G := chartForm x a v
  have he : slopeAt x v =ᶠ[𝓝 a] fun z => -G (L (a,z)).2 := by
    have ht : Tendsto (fun z : E => (a,z)) (𝓝 a) (𝓝 (a,a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (halfSquare_first H)] with z hz
    exact (hz v).trans (congrArg Neg.neg ((positive_chart
      ((chartAt E x).map_source (mem_chart_source E x))).symm _ _))
  have hi : HasFDerivAt (fun z : E => (a,z)) (ContinuousLinearMap.inr ℝ E E) a :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hL := (H.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp a hi
  have hd := (G.hasFDerivAt.comp a hL.snd).neg
  have h := hd.congr_of_eventuallyEq he
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro w
  change -G w = -G (fderiv ℝ L (a,a) (0,w)).2
  rw [H.vertical]

end
end PolarHeat.Riemann
