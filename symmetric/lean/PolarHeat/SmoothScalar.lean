/-
The center-chart definition of two derivatives is equivalent to C² regularity on the manifold.
-/
import PolarHeat.LaplacianTrace

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

theorem Twice.smooth (h : Twice E f) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 f := by
  intro x
  have hx := mem_chart_source E x
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hx)
  apply ((contMDiffAt_iff_contDiffAt.mpr (h x)).comp x hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
  simp only [inChart,Function.comp_apply,(chartAt E x).left_inv hy]

theorem twice_of_smooth (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 f) : Twice E f := by
  intro x
  have hz := (chartAt E x).map_source (mem_chart_source E x)
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (chartAt E x).symm (chartAt E x x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hz)
  exact contMDiffAt_iff_contDiffAt.mp ((h _).comp _ hc)

theorem Twice.local (h : Twice E f) (p : X) :
    ContDiffOn ℝ 2 (inChart E f p) (chartAt E p).target := by
  intro z hz
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (chartAt E p).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)
  exact (contMDiffAt_iff_contDiffAt.mp ((h.smooth _).comp z hc)).contDiffWithinAt
end
end PolarHeat.Riemann
