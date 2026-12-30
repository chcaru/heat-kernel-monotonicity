/-
Recover the precise roots, multiplicities and periods of any restricted presentation.
-/
import PolarHeat.MatchedRoots
import PolarHeat.IntrinsicFlat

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

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ)
    (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    (he : ∀ w : q.J.E, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo 0 w = e w)
include he

attribute [local instance] tangentFinite

omit [FiniteDimensional ℝ V] in
theorem periods_agree (v : V) :
    v ∈ Λ ↔ (e.toLinearIsometry.comp q.J.axis).equivRange v ∈
      (R.pair h (q.expo 0)).periods (R.intrinsic_flat h q e he) := by
  rw [← q.periods,R.agree h q e he]
  rw [← h.inj.eq_iff,R.Exp_image h]
  exact Iff.rfl

variable [Fintype ((R.pair h (q.expo 0)).Root (e.toLinearIsometry.comp q.J.axis).range)]

omit [FiniteDimensional ℝ V] in
theorem frames_agree : JacobiFrame.Aligned q.J
    ((R.pair h (q.expo 0)).frame (R.intrinsic_flat h q e he))
      (e.toLinearIsometry.comp q.J.axis).equivRange e := by
  constructor
  · intro v
    rfl
  intro v w
  rw [← R.jacobi h (q.expo 0) (R.intrinsic_flat h q e he)]
  exact R.transported_form h q e he v w

omit [FiniteDimensional ℝ V] in
theorem roots_agree : Nonempty (JacobiFrame.RootMatch Q ((R.pair h (q.expo 0)).roots (R.intrinsic_flat h q e he)) (e.toLinearIsometry.comp q.J.axis).equivRange) :=
  (R.frames_agree h q e he).matching q.simple ((R.pair h (q.expo 0)).simple (R.intrinsic_flat h q e he))
end Reflections

end
end PolarHeat.Riemann
