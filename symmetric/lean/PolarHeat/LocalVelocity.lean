/-
Squared speed of a differentiable germ, used for local inverses without a global smooth extension.
-/
import PolarHeat.VariationSpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
omit [FiniteDimensional ℝ T]

lemma local_velocity (hs : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,E) φ a) (v : T) :
    Tendsto (fun t : ℝ => dist (φ a) (φ (a+t • v))^2 / t^2) (𝓝[≠] 0)
      (𝓝 (‖mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a v‖^2)) := by
  let c := fun t : ℝ => a + t • v
  have he : c 0 = a := by simp [c]
  have hc : HasDerivAt c v 0 := by simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
  have hu := mdifferentiableAt_iff_differentiableAt.mpr hc.differentiableAt
  have hm : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,E) φ (c 0) := he.symm ▸ hs
  have hh := intrinsic_speed (hm.comp 0 hu)
  rw [mfderiv_comp _ hm hu,mfderiv_eq_fderiv] at hh
  change Tendsto _ _ (𝓝 (‖mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ (c 0) (deriv c 0)‖^2)) at hh
  erw [hc.deriv] at hh
  let H (z : T) := ‖mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ z v‖^2
  change Tendsto (fun t => dist (φ (c 0)) (φ (c t)) ^ 2 / t^2) _ (𝓝 (H (c 0))) at hh
  rwa [he] at hh
end
end PolarHeat.Riemann
