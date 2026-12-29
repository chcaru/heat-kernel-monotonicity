/-
Squared distances to nearby points realize each direction of the cotangent space up to scale.
-/
import PolarHeat.DistanceFirst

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


theorem choose_obs (x : X) {S : Set X} (hS : S ∈ 𝓝 x) (u : E) :
    ∃ y ∈ S, ContDiffAt ℝ ∞ (obs x y) (chartAt E x x) ∧
      ∃ t > (0:ℝ), ∀ w : E, fderiv ℝ (obs x y) (chartAt E x x) w =
        -(t * chartForm x (chartAt E x x) u w) := by
  let e := chartAt E x
  let a := e x
  obtain ⟨U,L,H⟩ := metric_normal (E := E) x
  have hc : Tendsto (fun t : ℝ => (a,t • u)) (𝓝[>] (0:ℝ)) (𝓝 (a,0)) := by
    apply tendsto_const_nhds.prodMk_nhds
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (continuousAt_id (x := (0:ℝ)) |>.smul (continuousAt_const (y := u))))
  have hd : Tendsto (endpoints U) (𝓝 (a,0)) (𝓝 (a,a)) := by
    have hh := H.inv.smooth.self_of_nhds.continuousAt.tendsto
    rwa [H.family.at_rest] at hh
  have hu := (continuousAt_snd.tendsto.comp (hd.comp hc))
  have hv : Tendsto e.symm (𝓝 a) (𝓝 x) := by
    have hh := (e.symm.continuousAt (e.map_source (mem_chart_source E x))).tendsto
    rwa [e.left_inv (mem_chart_source E x)] at hh
  obtain ⟨t,ht,h1,h2,h3,h4⟩ := (eventually_mem_nhdsWithin.and
    ((hc.eventually H.inv.left).and ((hu.eventually (obs_deriv H)).and
      (((hv.comp hu).eventually hS).and ((hv.comp hu).eventually (obs_smooth (E := E) x)))))).exists
  refine ⟨_,h3,h4,t,ht,fun w => ?_⟩
  refine (h2 w).trans ?_
  change -chartForm x a (L (endpoints U (a,t • u))).2 w = _
  change L (endpoints U (a,t • u)) = (a,t • u) at h1
  rw [h1]
  simp [a,e]

end
end PolarHeat.Riemann
