/-
Joint curvature eigenspaces coincide with the joint eigenspaces of the mixed bracket operators, at every frequency.
-/
import PolarHeat.CurvatureFlat
import PolarHeat.RootTransport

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
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {L : Submodule ℤ V}
    (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)

theorem joint_vectors (a : V) :
    JointVectors E x A a = ((R.pair h x).joint
      (SymmetricPair.square (F:=A.range) (π • A.equivRange a)) : Set (TangentSpace 𝓘(ℝ,E) x)) := by
  let M := R.pair h x
  have he (u v : V) : SymmetricPair.square (F:=A.range) (π • A.equivRange a)
      (A.equivRange u,A.equivRange v) = π*⟪a,u⟫ * (π*⟪a,v⟫) := by
    simp only [SymmetricPair.square,real_inner_smul_left,LinearIsometryEquiv.inner_map_map]
  apply Set.ext
  intro z
  rw [SetLike.mem_coe,M.mem_joint]
  simp only [JointVectors,Set.mem_setOf_eq]
  constructor
  · intro hz u v
    obtain ⟨p,rfl⟩ := A.equivRange.surjective u
    obtain ⟨q,rfl⟩ := A.equivRange.surjective v
    rw [he]
    exact (R.jacobi_curvature h x (A q) (A p) z).symm.trans (hz p q)
  intro hz u v
  rw [R.jacobi_curvature h,← he]
  exact hz (A.equivRange u) (A.equivRange v)

end Reflections
end
end PolarHeat.Riemann
