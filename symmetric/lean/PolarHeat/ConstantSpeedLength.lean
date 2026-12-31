/-
Length in Mathlib on any subinterval of a constant-speed curve.
-/
import PolarHeat.AffineMetricSpeed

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

variable {a b : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X] in
lemma length_of_speed (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioo a b, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1‖ = d) :
    pathELength 𝓘(ℝ,E) γ a b = ENNReal.ofReal ((b-a)*d) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have he : ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
      ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1‖ₑ = ENNReal.ofReal d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← h t ht,ofReal_norm]
  rw [lintegral_congr_ae he,setLIntegral_const,Real.volume_Ioo,
    ENNReal.ofReal_mul (sub_nonneg.mpr hab),mul_comm]

end Affine

end
end PolarHeat.Riemann
