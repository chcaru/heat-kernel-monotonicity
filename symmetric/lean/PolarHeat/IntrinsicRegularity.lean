/-
Rapid decay of ordinary manifold spectral projections implies smoothness on the entire manifold.
-/
import PolarHeat.RapidSmoothness
import PolarHeat.RecoverModes

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable {U : Rate E X → C(X,ℝ)} {u : X → ℝ} {x : X}

theorem rapid_smooth (s : Symmetric E X) (hf : D.Rapid (fun i => D.part i f)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := by
  intro p
  haveI : Nonempty X := ⟨p⟩
  have hh := D.recover_parts f hf.uniform
  obtain ⟨R⟩ := s.reflections
  have hd : ContDiffAt ℝ ∞ (inChart E f p) (chartAt E p p) :=
    contDiffAt_infty.mpr (hf.smooth_order s (u := f) (ContinuousMap.hasSum_apply hh) R p)
  have hx := mem_chart_source E p
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) p :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hx)
  apply ((contMDiffAt_iff_contDiffAt.mpr hd).comp p hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,inChart,(chartAt E p).left_inv hy]

end Decomposition

end
end PolarHeat.Riemann.Modes
