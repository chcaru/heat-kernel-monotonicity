/-
A diffeomorphism pulling back the metric tensor preserves path distance in both directions.
-/
import PolarHeat.ImmersionBounds

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    (f : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,E) Y X ∞)
    (h : ∀ y, ∀ v w : TangentSpace 𝓘(ℝ,F) y,
      ⟪mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y v,mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y w⟫ = ⟪v,w⟫)
include h

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [IsRiemannianManifold 𝓘(ℝ,F) Y] in
lemma length (y : Y) (v : TangentSpace 𝓘(ℝ,F) y) : ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y v‖ = ‖v‖ := by
  have h' := h y v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [IsRiemannianManifold 𝓘(ℝ,F) Y] in
lemma backwards (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f.symm x v‖ = ‖v‖ := by
  have hi : f ∘ f.symm = id := funext f.apply_symm_apply
  have h₁ := (f.contMDiff (f.symm x)).mdifferentiableAt (by simp)
  have h₂ := (f.symm.contMDiff x).mdifferentiableAt (by simp)
  have he : ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ f.symm) x v‖ = ‖v‖ := by
    rw [hi,mfderiv_id]
    rfl
  rw [mfderiv_comp x h₁ h₂] at he
  exact (length f h _ _).symm.trans he

theorem metric : Isometry f := by
  apply Isometry.of_dist_eq
  intro y z
  refine le_antisymm (ProductMetric.immersion_short f.contMDiff (length f h) y z) ?_
  simpa using ProductMetric.immersion_short f.symm.contMDiff (backwards f h) (f y) (f z)

end TensorIsometry

end
end PolarHeat.Riemann
