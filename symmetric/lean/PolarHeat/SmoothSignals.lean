/-
Smoothness of the distance functions as a map into the uniform function space.
-/
import PolarHeat.DistanceSignals
import PolarHeat.UniformParameter

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [CompactSpace X]
open Geometry
namespace Signal

variable {χ : ContDiffBump (0:ℝ)}
   (hχ : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞
      (fun p : X × X => fields χ p.1 p.2))
include hχ

set_option maxHeartbeats 800000 in
lemma smooth_chart (x : X) :
    ContDiffOn ℝ ∞ (fields χ ∘ (chartAt E x).symm) (chartAt E x).target := by
  apply Parameter.Smooth.smooth (G := E) (chartAt E x).open_target
  intro y v hv w hw
  have h1 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm v :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hv)
  have h2 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E y).symm w :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E y).open_target.mem_nhds hw)
  let Q := fun p : E × E => ((chartAt E x).symm p.1,(chartAt E y).symm p.2)
  have hQ : ContMDiffAt 𝓘(ℝ,E × E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ Q (v,w) :=
    (h1.comp (v,w) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)).prodMk
      (h2.comp (v,w) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
  exact contMDiffAt_iff_contDiffAt.mp ((hχ _).comp (v,w) hQ)

theorem smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,C(X,ℝ)) ∞ (fields (X := X) χ) := by
  intro x
  have h := mem_chart_source E x
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds h)
  have hs := (smooth_chart hχ x).contDiffAt
    ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source h))
  apply ((contMDiffAt_iff_contDiffAt.mpr hs).comp x hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds h] with y hy
  simp only [Function.comp_apply,(chartAt E x).left_inv hy]

end Signal

end
end PolarHeat.Riemann
