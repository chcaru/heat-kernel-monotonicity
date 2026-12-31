/-
Compute all universal fibers from curvature and return periods. For irreducible compact type the degree is finite.
-/
import PolarHeat.ClosedGeodesicClasses
import PolarHeat.FullSpanDegree
import PolarHeat.CurvatureEntry
import PolarHeat.NoFlatDirections

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (s : Symmetric E X) {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x}
    (q : CurvatureData E x A Q Λ)

attribute [local instance] tangentFinite

open Deck

include s q

theorem Symmetric.degree_on_axes {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {p : Y → X} (onto : Function.Surjective p) (c : IsCoveringMap p) (z : X) :
    Nonempty ((Λ ⧸ (corootSpan Q).comap Λ.subtype) ≃ {y // p y = z}) ∧
    (Finite {y // p y = z} ↔ curved Q = ⊤) ∧
    (CoverCriterion.CompactIrreducible E X →
      Finite {y // p y = z} ∧ Nat.card {y // p y = z} =
        Nat.card (Λ ⧸ (corootSpan Q).comap Λ.subtype)) := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  obtain ⟨b⟩ := s.curvature_iff.mpr ⟨x,A,q⟩
  obtain ⟨hf,he⟩ := b.degree_iff s onto c z
  refine ⟨b.sheets_on_cover s onto c z,hf,fun i => ?_⟩
  obtain ⟨Z,_,_,_,_,r,d,-⟩ := (CoverCriterion.irreducible s).mpr i
  have h := b.full_of_source s (d.source E)
  exact ⟨hf.mpr h,he h⟩

end
end PolarHeat.Riemann
