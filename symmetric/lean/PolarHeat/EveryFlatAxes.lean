/-
Every isometric parametrization of a maximal curvature-flat tangent subspace has a complete system of roots and periods.
-/
import PolarHeat.CurvatureRestricted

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

include R h in
theorem data_on_axes (hf : FlatAxes E x A) :
    ∃ (κ : Type) (_ : Fintype κ) (P : κ → Factor V) (Λ : Submodule ℤ V),
      CurvatureData E x A P Λ := by
  let M := R.pair h x
  have f : M.Flat A.range := (R.flat_iff h x A).mp hf
  haveI := M.root_finite f
  letI : Fintype (M.Root A.range) := Fintype.ofFinite _
  let P (i : M.Root A.range) : Factor V :=
    ⟨A.equivRange.symm (M.roots f i).a,(M.roots f i).m,(M.roots f i).nonneg⟩
  let r : JacobiFrame.RootMatch P (M.roots f) A.equivRange :=
    ⟨Equiv.refl _,fun _ => .inl (A.equivRange.apply_symm_apply _),fun _ => rfl⟩
  let L := (M.periods f).comap (A.equivRange.toLinearEquiv.toLinearMap.restrictScalars ℤ)
  refine ⟨M.Root A.range,inferInstance,P,L,R.to_curvature h x A f r
    ⟨M.positive_rank f,?_⟩ (fun i => ?_) (fun v => ?_)⟩
  · intro i j hi
    apply (M.simple f).distinct
    rcases hi with hi|hi
    · exact .inl (A.equivRange.symm.injective hi)
    exact .inr (A.equivRange.symm.injective (by rw [map_neg]; exact hi))
  · exact (map_ne_zero_iff _ A.equivRange.symm.injective).mpr (M.roots_ne f i)
  change A.equivRange v ∈ M.periods f ↔ _
  rw [← (R.restricted h x f).periods,R.endpoint h]
  change R.Exp h x (A v) = R.Exp h x 0 ↔ x = R.Exp h x (A v)
  rw [R.Exp_zero,eq_comm]

end Reflections
end
end PolarHeat.Riemann
