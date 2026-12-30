/-
Every full-tangent Jacobi presentation identifies a maximal flat of the intrinsic symmetric pair.
-/
import PolarHeat.CanonicalExponential
import PolarHeat.CommutingRays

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
theorem intrinsic_flat :
    (R.pair h (q.expo 0)).Flat (e.toLinearIsometry.comp q.J.axis).range := by
  let x := q.expo 0
  let M := R.pair h x
  constructor
  · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    apply (R.commute_iff h x (e (q.J.axis v)) (e (q.J.axis w))).mpr
    intro t
    rw [← map_smul,← map_smul,R.transported_form h q e he,e.norm_map]
    exact q.J.full_length (LinearMap.mem_range_self q.J.axis.toLinearMap w) _
  intro w hw
  obtain ⟨z,rfl⟩ := e.surjective w
  have hh (v : V) : q.J.form v z = ‖z‖^2 := by
    have hc : Commute (M.P (e z)) (M.P (e (q.J.axis v))) :=
      hw _ (show _ ∈ (e.toLinearIsometry.comp q.J.axis).range from ⟨v,rfl⟩)
    have h₁ := (R.commute_iff h x _ _).mp hc.symm 1
    rw [one_smul,R.transported_form h q e he,e.norm_map] at h₁
    exact h₁
  obtain ⟨v,hv⟩ := q.J.axis_of_full q.nonzero hh
  exact ⟨v,congrArg e hv⟩
end Reflections

end
end PolarHeat.Riemann
