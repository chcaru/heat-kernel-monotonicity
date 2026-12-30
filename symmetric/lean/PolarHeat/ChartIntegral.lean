/-
Integration in a coordinate patch for the intrinsic Riemannian volume.
-/
import PolarHeat.ContinuousLaplacian
import PolarHeat.VolumeNormalization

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

namespace Volume
omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem patch_integral (p : X) (hf : Continuous f) :
    (∫ x, f x ∂patch E p) =
    letI := borel E
    letI : BorelSpace E := ⟨rfl⟩
    ∫ z in (chartAt E p).target, density E p z * inChart E f p z := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let c := chartAt E p
  have hm := c.open_target.measurableSet
  have ha := c.continuousOn_symm.aemeasurable
    (μ := volume.withDensity (fun z => ENNReal.ofReal (density E p z))) hm
  have hh : ContinuousOn (density E p) c.target :=
    fun _ hz => (at_cont hz).continuousWithinAt
  have hu := (hh.aemeasurable (μ := volume) hm).ennreal_ofReal
  rw [patch,integral_map ha hf.aestronglyMeasurable,restrict_withDensity hm,
    integral_withDensity_eq_integral_toReal_smul₀ hu
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hm (fun z hz => by rw [ENNReal.toReal_ofReal (at_pos hz).le];rfl)

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem Raw.integral_patch (h : Raw E μ) (p : X)
    (hz : ∀ y ∉ (chartAt E p).source, f y = 0) :
    (∫ x, f x ∂μ) = (∫ x, f x ∂patch E p) := by
  have he : μ.restrict (chartAt E p).source = (patch E p).restrict (chartAt E p).source := by
    ext s hs
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
    exact h p _ (hs.inter (chartAt E p).open_source.measurableSet) Set.inter_subset_right
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hz,he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
end Volume
end
end PolarHeat.Riemann
