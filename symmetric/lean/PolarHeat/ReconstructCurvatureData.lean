/-
From a complete root match and the return condition to all joint eigenvector tests and multiplicities.
-/
import PolarHeat.ReadCurvatureData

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

theorem to_curvature (f : (R.pair h x).Flat A.range)
    (r : JacobiFrame.RootMatch Q ((R.pair h x).roots f) A.equivRange)
    (d : PDE.Simple Q) (n : ∀ i, (Q i).a ≠ 0)
    (e : ∀ v, v ∈ L ↔ Endpoint E x (A v) x) : CurvatureData E x A Q L := by
  refine ⟨(R.flat_iff h x A).mpr f,e,d,n,?_,R.curvature_rank h x A f r⟩
  intro a ha
  rw [R.joint_vectors h]
  exact (R.pair h x).matched_joint f A.equivRange r a ha

end Reflections
end
end PolarHeat.Riemann
