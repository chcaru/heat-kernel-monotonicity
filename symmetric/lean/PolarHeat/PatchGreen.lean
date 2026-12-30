/-
One compactly supported test in a chart gives a Green identity for the intrinsic Laplacian.
-/
import PolarHeat.LocalGreenFormula
import PolarHeat.ChartIntegral
import PolarHeat.LaplacianSum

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

omit [MeasurableSpace X] [BorelSpace X] in
theorem Twice.vanish_laplace (h : Twice E f) (hz : x ∉ tsupport f) : laplacian E f x = 0 := by
  let c := chartAt E x
  have hx := mem_chart_source E x
  have ht := c.map_source hx
  have hu := h.chart_laplace ht
  rw [c.left_inv hx] at hu
  have he : inChart E f x =ᶠ[𝓝 (c x)] fun _ => 0 := by
    have hh := notMem_tsupport_iff_eventuallyEq.mp hz
    have hc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      simpa only [c.left_inv hx] using (c.symm.continuousAt ht).tendsto
    exact hc.eventually hh
  rw [hu,delta_congr _ he,delta_const]

namespace Volume
theorem patch_green (hu : Twice E u) (hf : Twice E f)
    (hk : HasCompactSupport u) (hp : tsupport u ⊆ (chartAt E p).source) :
    (∫ y, u y * laplacian E f y - f y * laplacian E u y ∂patch E p) = 0 := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let c := chartAt E p
  have hc := hk.isCompact.image_of_continuousOn (c.continuousOn.mono hp)
  have hs : c '' tsupport u ⊆ c.target := (Set.image_mono hp).trans_eq c.image_source_eq_target
  have ha (z) (hz : z ∈ c.target) (hn : z ∉ c '' tsupport u) : inChart E u p z = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (show c.symm z ∉ tsupport u from
      fun h => hn ⟨_,h,c.right_inv hz⟩)).self_of_nhds
  have h := Flux.local_green c.open_target hc hs (g := chartForm p)
    (fun _ hz => positive_chart hz) (chartForm_smooth p)
    (fun _ hz => at_pos hz) (hu.local p) (hf.local p) ha
  rw [patch_integral (f := fun y => u y * laplacian E f y - f y * laplacian E u y) p ((hu.smooth.continuous.mul hf.continuous_laplacian).sub
    (hf.smooth.continuous.mul hu.continuous_laplacian))]
  rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure E) Measure.addHaar,
    Measure.restrict_smul,integral_smul_nnreal_measure]
  suffices he : (∫ z in c.target, density E p z *
      inChart E (fun y => u y * laplacian E f y - f y * laplacian E u y) p z
        ∂Measure.addHaar) = 0 by rw [he,smul_zero]
  refine Eq.trans (setIntegral_congr_fun c.open_target.measurableSet ?_) h
  intro z hz
  simp only [inChart,hf.chart_laplace hz,hu.chart_laplace hz]
  rfl
end Volume
end
end PolarHeat.Riemann
