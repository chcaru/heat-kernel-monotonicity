/-
Identify Fourier probability measure with the pushforward of the normalized cell measure.
-/
import PolarHeat.TorusAtlas
import PolarHeat.PeriodAverage

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


open Module FlatLaw Harmonic
open scoped ENNReal Pointwise

variable [FiniteDimensional ℝ E] {n : ℕ} (b : Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))]


local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem preimage_measure {A : Set (Flat (periods b))} (hA : MeasurableSet A) :
    law b A = regionLaw b ((proj (periods b)) ⁻¹' A) := by
  haveI := total_region b
  have h := chart_mean b (fun y => A.indicator (fun _ => (1:ℂ)) ((coords b).symm y))
  have he (x : E) : (coords b).symm (wrap b x) = proj (periods b) x := by
    rw [← coord_proj,(coords b).symm_apply_apply]
  simp_rw [he] at h
  have hp := (projection (periods b)).continuous.measurable
  simp_rw [← Set.indicator_comp_right (proj (periods b)),
    ← Set.indicator_comp_right (coords b).symm] at h
  rw [integral_indicator (hA.preimage hp),
    integral_indicator (hA.preimage (coords b).symm.measurable)] at h
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [law,Measure.map_apply (coords b).symm.measurable hA]
  simpa [Function.comp_def,measureReal_def] using congrArg Complex.re h.symm

end
end PolarHeat.Riemann.Torus
