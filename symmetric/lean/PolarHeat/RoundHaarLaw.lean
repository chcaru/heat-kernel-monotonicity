/-
Orthogonal invariance of the normalized Euclidean surface measure.
-/
import PolarHeat.RoundHaarAction

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

open scoped Pointwise ENNReal

abbrev surface (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  (volume : Measure V).toSphere

def uniform (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Measure (S V) :=
  ((surface V) Set.univ)⁻¹ • surface V

instance probability [Nontrivial V] : IsProbabilityMeasure (uniform V) := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))
    (measure_ne_top _ _)

theorem orthogonal (T : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (act T) (uniform V) (uniform V) := by
  apply MeasurePreserving.smul_measure
  refine ⟨(act T).continuous.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply (act T).continuous.measurable hA,surface,Measure.toSphere_apply' volume hA,
    Measure.toSphere_apply' volume ((act T).continuous.measurable hA),cone T]
  exact congrArg (_ * ·)
    (T.measurePreserving.measure_preimage_emb T.toMeasurableEquiv.measurableEmbedding _)

theorem invariant (T : V ≃ₗᵢ[ℝ] V) (f : S V → ℝ) :
    (∫ x, f (act T x) ∂uniform V) = ∫ x, f x ∂uniform V :=
  (orthogonal T).integral_comp (act T).toMeasurableEquiv.measurableEmbedding f

end
end PolarHeat.Round.Harmonics
