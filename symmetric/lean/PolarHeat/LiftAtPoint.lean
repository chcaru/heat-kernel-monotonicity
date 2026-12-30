/-
The derivative of a lifted pointed isometry is minus the identity if it is so downstairs.
-/
import PolarHeat.MoveReflection

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  {p : Y → X}

open Set Metric

namespace SmoothCover
variable {E} (e : SmoothCover E p)

include e

theorem injective (y : Y) : Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y) := by
  intro u v he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← e.tangent.speed y (u-v),map_sub,he,sub_self,norm_zero]

theorem atPoint {y : Y} {s : X ≃ᵢ X} (hs : AtPoint E (p y) s)
    (f : Y ≃ᵢ Y) (hf : f y = y) (hi : Function.Involutive f)
    (hp : ∀ z, p (f z) = s (p z)) : AtPoint E y f := by
  have he : p ∘ f = s ∘ p := funext hp
  have hc : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f := fun x =>
    e.lift f.continuous.continuousAt (by rw [he];exact (hs.2.2.1.comp e.tangent.smooth) x)
  refine ⟨hf,hi,hc,fun v => ?_⟩
  have hd := mfderiv_comp y ((e.tangent.smooth (f y)).mdifferentiableAt (by simp))
    ((hc y).mdifferentiableAt (by simp))
  rw [he,mfderiv_comp y ((hs.2.2.1 (p y)).mdifferentiableAt (by simp))
    ((e.tangent.smooth y).mdifferentiableAt (by simp))] at hd
  have hh : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) s (p y) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y v) =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p (f y) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y v) :=
    DFunLike.congr_fun hd v
  rw [hs.2.2.2] at hh
  apply e.injective y
  rw [map_neg]
  have hpd : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p (f y)) =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y := congrArg (fun z =>
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p z)) hf
  exact (DFunLike.congr_fun hpd _).symm.trans hh.symm
end SmoothCover
end
end PolarHeat.Riemann
