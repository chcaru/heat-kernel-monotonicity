/-
An arc through the center of a normal window admits a smooth logarithm near zero.
-/
import PolarHeat.TravelTransvections
import PolarHeat.ExponentialTrial
import PolarHeat.MotionField

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

open SymmetricPair Set
variable {Z : Type} {f : X → Z}

variable [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]

theorem lift_at_origin {c : ℝ → X} (hc : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c 0)
    (hc₀ : c 0 = x) :
    ∃ z : ℝ → TangentSpace 𝓘(ℝ,E) x, ContDiffAt ℝ ∞ z 0 ∧ z 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, R.Exp h x (z t) = c t := by
  obtain ⟨g,U,w⟩ := R.window h x
  let z := Function.invFunOn (R.Exp h x) U
  have he : R.Exp h x 0 = c 0 := (R.Exp_zero h x).trans hc₀.symm
  refine ⟨z ∘ c,contMDiffAt_iff_contDiffAt.mp ?_,?_,?_⟩
  · have hi := w.inverse w.origin
    rw [he] at hi
    exact hi.comp _ hc
  · rw [Function.comp_apply,← he]
    exact w.one.leftInvOn_invFunOn w.origin
  have ht : ∀ᶠ y in 𝓝 (c 0), R.Exp h x (z y) = y := by
    rw [← he,← open_of_surjective (w.smooth 0) ((w.regular w.origin).onto w.smooth),
      eventually_map]
    filter_upwards [w.domain.mem_nhds w.origin] with a ha
    exact congrArg _ (w.one.leftInvOn_invFunOn ha)
  exact hc.continuousAt.eventually ht
end Reflections

end
end PolarHeat.Riemann
