/-
A smooth kernel on a compact manifold gives a smooth map into the square-integrable functions.
-/
import PolarHeat.ClassicalSandwich
import PolarHeat.UniformParameter

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t u : ℝ} {x y : X}

namespace HeatKernel
variable (k : HeatKernel E μ K)

open Representation
variable [IsProbabilityMeasure μ] {s : ℝ}
    (bal : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)

set_option maxHeartbeats 800000 in
omit [IsProbabilityMeasure μ] [BorelSpace X] in
theorem section_smooth [IsManifold 𝓘(ℝ,E) ∞ X] (ht : 0 < t)
    (h : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry (K t))) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,C(X,ℝ)) ∞ (k.sectionAt t) := by
  intro x
  have hs : ContDiffOn ℝ ∞ (k.sectionAt t ∘ (chartAt E x).symm) (chartAt E x).target := by
    apply Geometry.Parameter.Smooth.smooth (G := E) (chartAt E x).open_target
    intro y v hv w hw
    have h1 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm v :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hv)
    have h2 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E y).symm w :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E y).open_target.mem_nhds hw)
    let Q := fun p : E × E => ((chartAt E x).symm p.1,(chartAt E y).symm p.2)
    have hQ : ContMDiffAt 𝓘(ℝ,E × E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ Q (v,w) :=
      (h1.comp (v,w) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)).prodMk
        (h2.comp (v,w) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
    have he : Geometry.Parameter.localForm E (k.sectionAt t ∘ (chartAt E x).symm) y =
        Function.uncurry (K t) ∘ Q := funext fun z => k.section_apply ht _ _
    rw [he]
    exact contMDiffAt_iff_contDiffAt.mp ((h _).comp (v,w) hQ)
  have hx := mem_chart_source E x
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hx)
  have hd := hs.contDiffAt ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source hx))
  apply ((contMDiffAt_iff_contDiffAt.mpr hd).comp x hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,(chartAt E x).left_inv hy]

theorem signal_smooth [IsManifold 𝓘(ℝ,E) ∞ X] (ht : 0 < t)
    (h : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry (K t))) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Lp ℝ 2 μ) ∞ (k.signal t) :=
  (ContinuousMap.toLp 2 μ ℝ).contMDiff.comp (k.section_smooth ht h)

end HeatKernel
end
end PolarHeat.Riemann
