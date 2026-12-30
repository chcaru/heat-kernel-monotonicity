/-
The derivative of a heat-kernel row along a curve in the uniform norm and in coordinates.
-/
import PolarHeat.CompactHeatSmooth

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

variable {c : ℝ → X} (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0)
include hc

def velocity (c : ℝ → X) (t : ℝ) : C(X,ℝ) :=
  deriv (k.sectionAt t ∘ c) 0

theorem along (ht : 0 < t) :
    HasDerivAt (k.sectionAt t ∘ c) (k.velocity c t) 0 :=
  (mdifferentiableAt_iff_differentiableAt.mp
    (((k.smooth_rows ht (c 0)).mdifferentiableAt (by simp)).comp 0 hc)).hasDerivAt

omit k [IsRiemannianManifold 𝓘(ℝ,E) X] [CompactSpace X] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  [BorelSpace X] [MeasurableSpace X] [RiemannianBundle
    (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma chart_velocity :
    ∃ v, HasDerivAt (chartAt E (c 0) ∘ c) v 0 := by
  have hx := mem_chart_source E (c 0)
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (c 0)) (c 0) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E (c 0)).open_source.mem_nhds hx)
  exact ⟨_,(mdifferentiableAt_iff_differentiableAt.mp
    ((hh.mdifferentiableAt (by simp)).comp 0 hc)).hasDerivAt⟩

theorem velocity_chart (ht : 0 < t) {v : E}
    (hv : HasDerivAt (chartAt E (c 0) ∘ c) v 0) :
    k.velocity c t =
      fderiv ℝ (k.sectionAt t ∘ (chartAt E (c 0)).symm) (chartAt E (c 0) (c 0)) v := by
  have hx := mem_chart_source E (c 0)
  have hp := (chartAt E (c 0)).map_source hx
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (c 0)).symm (chartAt E (c 0) (c 0)) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E (c 0)).open_target.mem_nhds hp)
  have hd := (contMDiffAt_iff_contDiffAt.mp
    ((k.smooth_rows ht _).comp _ hh)).differentiableAt (by simp)
  refine (k.along hc ht).unique ((hd.hasFDerivAt.comp_hasDerivAt 0 hv).congr_of_eventuallyEq ?_)
  filter_upwards [hc.continuousAt.eventually ((chartAt E (c 0)).open_source.mem_nhds hx)]
    with s hs
  simp only [Function.comp_apply,(chartAt E (c 0)).left_inv hs]

end HeatKernel
end
end PolarHeat.Riemann
