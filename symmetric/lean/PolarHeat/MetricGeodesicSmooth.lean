/-
Smoothness of every real-parameter metric geodesic, including constant curves.
-/
import PolarHeat.SmoothSpraySolutions
import PolarHeat.AffineGeodesicCriterion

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

theorem smooth (h : Geodesic d γ) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ := by
  intro t
  obtain ⟨f,hf⟩ := spray_at (E:=E) h t
  let e := chartAt E (γ t)
  have hu : ∀ᶠ u in 𝓝 t, γ u ∈ e.source :=
    h.continuous.continuousAt.eventually (e.open_source.mem_nhds (mem_chart_source _ _))
  have hc : ContDiffAt ℝ ∞ f t := by
    apply smooth_solution (g:=chartForm (γ t))
    filter_upwards [hf,hu] with u hh hs
    have hx : (f u).1 ∈ e.target := hh.1 ▸ e.map_source hs
    exact ⟨hh.2,(chartForm_smooth _).contDiffAt (e.open_target.mem_nhds hx),
      positive_chart hx⟩
  have hh : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (e ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mpr (hc.fst.congr_of_eventuallyEq (hf.mono fun _ a => a.1))
  have hk : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm (e (γ t)) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hu.self_of_nhds))
  exact (hk.comp t hh).congr_of_eventuallyEq (hu.mono fun _ hx => (e.left_inv hx).symm)

end Affine

end
end PolarHeat.Riemann
