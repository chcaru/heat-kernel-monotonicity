/-
The order of the fundamental group equals the number of sheets over any point of any universal cover.
-/
import PolarHeat.RestrictedRootSet
import PolarHeat.ThroughTangent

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

include s q in
theorem Symmetric.index_on_axes (i : CoverCriterion.CompactIrreducible E X) :
    Finite (FundamentalGroup X x) ∧
    Nat.card (FundamentalGroup X x) = Nat.card (Λ ⧸ (corootSpan Q).comap Λ.subtype) := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  obtain ⟨e,-⟩ := s.period_classes q
  obtain ⟨b⟩ := s.curvature_iff.mpr ⟨x,A,q⟩
  haveI := (b.finite_periods_iff s).mpr (s.root_data q i).1.full
  let f := e.toEquiv.trans Additive.toMul
  exact ⟨Finite.of_equiv _ f,Nat.card_congr f.symm⟩

include s in
theorem Symmetric.sheet_count (i : CoverCriterion.CompactIrreducible E X) (x : X)
    {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] {p : Y → X}
    (onto : Function.Surjective p) (c : IsCoveringMap p) (z : X) :
    Finite {y // p y = z} ∧ Nat.card {y // p y = z} = Nat.card (FundamentalGroup X x) := by
  obtain ⟨F,_,h⟩ := s.through_axes x 0
  obtain ⟨ι,_,P,L,b⟩ := s.on_axes h
  obtain ⟨hf,he⟩ := (s.degree_on_axes b onto c z).2.2 i
  exact ⟨hf,he.trans (s.index_on_axes b i).2.symm⟩

end
end PolarHeat.Riemann
