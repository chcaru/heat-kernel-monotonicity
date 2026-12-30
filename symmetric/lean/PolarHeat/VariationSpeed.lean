/-
Read the full squared differential from the intrinsic distance, and recognize an initial isometry.
-/
import PolarHeat.IntrinsicSpeed
import PolarHeat.IntrinsicLaplacian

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

theorem variation_speed (hs : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ) (v : T) :
    Tendsto (fun t : ℝ => dist (φ a) (φ (a+t • v))^2 / t^2) (𝓝[≠] 0)
      (𝓝 (‖mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a v‖^2)) := by
  let c := fun t : ℝ => a + t • v
  have hc : HasDerivAt c v 0 := by simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
  have hu := mdifferentiableAt_iff_differentiableAt.mpr hc.differentiableAt
  have h₁ := (hs (c 0)).mdifferentiableAt (by simp)
  have hh := intrinsic_speed (h₁.comp 0 hu)
  rw [mfderiv_comp _ h₁ hu,mfderiv_eq_fderiv] at hh
  change Tendsto _ _ (𝓝 (‖mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ (c 0) (deriv c 0)‖^2)) at hh
  erw [hc.deriv] at hh
  let H (z : T) := ‖mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ z v‖^2
  change Tendsto (fun t => dist (φ (c 0)) (φ (c t)) ^ 2 / t^2) _ (𝓝 (H (c 0))) at hh
  rw [show c 0 = a by simp [c]] at hh
  exact hh

attribute [local instance] tangentFinite

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma initial_isometry {φ : E → X} (h : ∀ w : E, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ 0 w‖ = ‖w‖) :
    ∃ A : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (φ 0),
      ∀ w, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ 0 w = A w := by
  let A : E →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (φ 0) :=
    ⟨(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ 0).toLinearMap,h⟩
  have ha : Function.Surjective A :=
    (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap A.injective rfl).surjective
  exact ⟨LinearIsometryEquiv.ofSurjective A ha,fun _ => rfl⟩
end
end PolarHeat.Riemann
