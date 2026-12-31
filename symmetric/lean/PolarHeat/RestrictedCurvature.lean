/-
Every restricted presentation of the manifold measures exactly the mixed Jacobi eigenspaces, with their actual dimensions and the geodesic return lattice.
-/
import PolarHeat.CurvatureRestricted
import PolarHeat.CanonicalRoots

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
include R h in
theorem restricted_curvature :
    CurvatureData E (q.expo 0) (e.toLinearIsometry.comp q.J.axis) Q Λ := by
  let x := q.expo 0
  let A := e.toLinearIsometry.comp q.J.axis
  let M := R.pair h x
  have f : M.Flat A.range := R.intrinsic_flat h q e he
  haveI := M.root_finite f
  letI : Fintype (M.Root A.range) := Fintype.ofFinite _
  obtain ⟨r⟩ := R.roots_agree h q e he
  refine R.to_curvature h x A f r q.simple q.nonzero (fun v => ?_)
  rw [← q.periods,R.endpoint h,R.agree h q e he]
  exact eq_comm

end Reflections
end
end PolarHeat.Riemann
