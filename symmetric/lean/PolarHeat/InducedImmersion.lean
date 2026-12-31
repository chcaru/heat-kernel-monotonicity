/-
Under the induced Riemannian metric an ambient orthogonal motion preserving the submanifold is intrinsically distance preserving.
-/
import PolarHeat.ChordDerivative
import PolarHeat.LiftPathLength

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {b : X → H} {f : X → X} {A : H →L[ℝ] H}

structure Induced (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (b : X → H) : Prop where
  inj : Function.Injective b
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ b
  norm : ∀ x, ∀ v : TangentSpace 𝓘(ℝ,E) x, ‖(show H from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x v)‖ = ‖v‖

namespace Induced
variable (h : Induced E b)
include h
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]

lemma tangent (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (he : ∀ x, b (f x) = A (b x)) (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b (f x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f x v) =
      A (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x v) := by
  have g : b ∘ f = A ∘ b := funext he
  have m := mfderiv_comp x ((h.smooth _).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  rw [g,mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.mpr A.differentiableAt)
    ((h.smooth _).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,A.fderiv] at m
  exact (DFunLike.congr_fun m v).symm

lemma preserves (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (he : ∀ x, b (f x) = A (b x)) (hi : ∀ v, ‖A v‖ = ‖v‖) : TangentIsometry E f := by
  refine ⟨hf,fun x v => ?_⟩
  rw [← h.norm, h.tangent hf he,hi,h.norm]

end Induced

end ChordAtlas
end
end PolarHeat.Riemann
