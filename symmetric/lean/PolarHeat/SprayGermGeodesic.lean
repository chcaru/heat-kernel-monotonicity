/-
The classical chart equation on neighborhoods implies the metric geodesic property everywhere.
-/
import PolarHeat.RecoverMetricSpeed
import PolarHeat.MetricSprayGerm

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

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

open IntervalChart
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem spray_geodesic (h : Continuous γ) (a : ∀ c, SprayAt E γ c) :
    ∃ d, Geodesic d γ := by
  apply of_segments
  intro c
  obtain ⟨f,hf⟩ := a c
  obtain ⟨U,L,H⟩ := metric_normal (E:=E) (γ c)
  obtain ⟨δ,hδ,hs⟩ := small_segment H
  let e := chartAt E (γ c)
  have he : ∀ᶠ t in 𝓝 c, e.symm (f t).1 = γ t := by
    filter_upwards [hf,h.continuousAt.eventually
      (e.open_source.mem_nhds (mem_chart_source E _))] with t ht ht'
    rw [← ht.1]
    exact e.left_inv ht'
  have ha := shrink (c:=c) (P:=fun _ t => e.symm (f t).1 = γ t)
    ((show ContinuousAt (@Prod.snd ℝ ℝ) (0,c) from continuousAt_snd).eventually he)
  have hd := compress (hf.mono fun _ hh => hh.2) hδ
  obtain ⟨r,hr,hb,hg,hm⟩ := (eventually_mem_nhdsWithin.and (ha.and hd)).exists
  rw [← hf.self_of_nhds.1] at hm
  have h' := hs _ hg hm
  refine ⟨r,hr,fun a ha b hb' => ?_⟩
  have he' := h' a ha b hb'
  change dist (e.symm (f (win c r a)).1) (e.symm (f (win c r b)).1) =
    |a-b| * dist (e.symm (f (win c r 0)).1) (e.symm (f (win c r 1)).1) at he'
  rw [hb a ha,hb b hb',hb 0 (by simp),hb 1 (by simp)] at he'
  exact he'

end Affine

end
end PolarHeat.Riemann
