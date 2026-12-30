/-
The connected isometry and connected transvection stabilizers have the same continuous invariants.
-/
import PolarHeat.PointwiseRepresentation
import PolarHeat.TransvectionBrackets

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

theorem pole_of_rotation (hi : (R.orbit h x).RotInvariant f) :
    PoleInvariant R.s x f := by
  let M := R.pair h x
  obtain ⟨J,hj,hc⟩ := h.inverse_representation
  have hsub : connectedIsotropy R.s x ⊆
      {u | ∃ e ∈ transvections R.s, e x = x ∧ u = e} := connectedComponentIn_subset _ _
  have hg : J '' connectedIsotropy R.s x ⊆ M.fullK.component.carrier := by
    have hp : ContinuousOn J (connectedIsotropy R.s x) := by
      refine hc.mono fun u hu => ?_
      obtain ⟨e,_,_,rfl⟩ := hsub hu
      exact mem_range_self e
    apply (isPreconnected_connectedComponentIn.image J hp).subset_connectedComponentIn
    · exact ⟨id,mem_connectedComponentIn ⟨1,Subgroup.one_mem _,rfl,rfl⟩,
        (hj (IsometryEquiv.refl X)).trans h.one⟩
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨e,_,he,rfl⟩ := hsub hu
    rw [hj]
    exact ⟨⟨e,rfl⟩,(h.apply e x).trans (congrArg b he)⟩
  intro u hu y
  have hj' := hi ⟨_,hg ⟨u,hu,rfl⟩⟩ y
  obtain ⟨e,_,_,rfl⟩ := hsub hu
  change f (h.move (J e) y) = _ at hj'
  rwa [hj,h.move_rep] at hj'

variable [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)} (ha : (R.pair h x).Flat F)
    [Fintype ((R.pair h x).Root F)] [TopologicalSpace Z] [T2Space Z]

include ha in
theorem isotropy_iff (hf : Continuous f) :
    PoleInvariant R.s x f ↔ (R.orbit h x).RotInvariant f :=
  ⟨fun hi => R.rotation_of_pole h x hf hi ha,R.pole_of_rotation h x⟩
end Reflections

end
end PolarHeat.Riemann
