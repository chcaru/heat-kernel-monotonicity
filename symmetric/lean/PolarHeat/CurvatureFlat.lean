/-
A tangent plane is maximal Jacobi-flat precisely when it is a maximal commuting subspace of translations.
-/
import PolarHeat.IntrinsicCurvature
import PolarHeat.CurvatureData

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

include R h in
theorem flat_iff : FlatAxes E x A ↔ (R.pair h x).Flat A.range := by
  let M := R.pair h x
  have hc (v : V) (z : TangentSpace 𝓘(ℝ,E) x) :
      curvatureAt E x z (A v) (A v) = 0 ↔ Commute (M.P (A v)) (M.P z) := by
    rw [R.jacobi_curvature h]
    exact M.jac_kernel
  constructor
  · intro f
    constructor
    · rintro _ ⟨v,rfl⟩ z hz
      exact (hc v z).mp ((f z).mp hz v)
    intro z hz
    apply (f z).mpr
    intro v
    exact (hc v z).mpr (hz _ ⟨v,rfl⟩).symm
  intro f z
  constructor
  · intro hz v
    exact (hc v z).mpr (f.abelian _ ⟨v,rfl⟩ _ hz)
  intro hz
  apply f.central
  rintro _ ⟨v,rfl⟩
  exact ((hc v z).mp (hz v)).symm

end Reflections
end
end PolarHeat.Riemann
