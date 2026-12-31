/-
A curvature presentation yields the precise signed root match, with every multiplicity fixed by the manifold.
-/
import PolarHeat.CurvatureJoint
import PolarHeat.MatchedJointSpectrum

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

open Real PDE Module
attribute [local instance] tangentFinite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {Q : ι → Factor V} {L : Submodule ℤ V}
    (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)

theorem match_curvature (q : CurvatureData E x A Q L)
    (f : (R.pair h x).Flat A.range) :
    Nonempty (JacobiFrame.RootMatch Q ((R.pair h x).roots f) A.equivRange) := by
  apply (R.pair h x).frequency_bijection f A.equivRange q.simple q.nonzero
  · intro a ha
    have he := q.roots a ha
    rw [R.joint_vectors h] at he
    exact he
  intro i
  rw [q.rank,R.joint_vectors h,Submodule.span_eq]

theorem curvature_rank (f : (R.pair h x).Flat A.range)
    (r : JacobiFrame.RootMatch Q ((R.pair h x).roots f) A.equivRange) (i : ι) :
    (Q i).m = (finrank ℝ (Submodule.span ℝ (JointVectors E x A (Q i).a)) : ℝ) := by
  rw [R.joint_vectors h,Submodule.span_eq]
  exact (R.pair h x).matched_rank f A.equivRange r i

end Reflections
end
end PolarHeat.Riemann
