/-
The symmetry depends continuously on the pair of points and reverses the initial velocity.
-/
import PolarHeat.MetricReflections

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


namespace Reflection

open Change Join
variable {e : X ≃ᵢ X} {a b : X}

variable (A : Reflections E X) [CompactSpace X]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma joint (a b : X) : ContinuousAt (fun p : X × X => A.s p.1 p.2) (a,b) := by
  let f (p : X × X) := dist p.2 b + dist (A.s p.1 b) (A.s a b)
  have hc : Continuous f :=
    (continuous_snd.dist continuous_const).add
      (((A.metric.varies b).comp continuous_fst).dist continuous_const)
  have ht : Tendsto f (𝓝 (a,b)) (𝓝 0) := by
    simpa only [f,dist_self,add_zero] using hc.tendsto (a,b)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards with p
  have h := dist_triangle (A.s p.1 p.2) (A.s p.1 b) (A.s a b)
  rw [(A.s p.1).dist_eq] at h
  exact h

theorem velocity (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∀ᶠ ab : X × X in 𝓝 (x,x),
    let C := chartAt E x
    let v := L (C ab.1,C ab.2)
    L (C ab.1,C (A.s ab.1 ab.2)) = (v.1,-v.2) := by
  have ht : Tendsto (fun p : X × X => (p.1,A.s p.1 p.2)) (𝓝 (x,x)) (𝓝 (x,x)) := by
    have h := (continuousAt_fst (p := (x,x))).prodMk_nhds (joint A x x)
    simpa only [(A.point x).1] using h
  filter_upwards [obs_near H,ht.eventually (obs_near H),
    continuousAt_fst.eventually ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))]
    with ab h h' ha
  obtain ⟨_,_,pos,hl,hd⟩ := h
  obtain ⟨_,_,_,hl',hd'⟩ := h'
  have hs := neg_slope (A.point ab.1) ha hd.differentiableAt
  rw [hd'.fderiv,hd.fderiv] at hs
  refine Prod.ext ((congrArg Prod.fst hl').trans (congrArg Prod.fst hl).symm) ?_
  apply pos.invertible.injective
  exact (neg_injective hs).trans (map_neg _ _).symm

end Reflection

end
end PolarHeat.Riemann
