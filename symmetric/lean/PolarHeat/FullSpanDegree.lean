/-
The degree is finite exactly when the restricted roots span. In this case it is the period index.
-/
import PolarHeat.UniversalDegree
import PolarHeat.FinitePeriodsSpan
import PolarHeat.FiniteFibres

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

open Deck

include q s

theorem Restricted.finite_periods_iff :
    Finite (Λ ⧸ (corootSpan Q).comap Λ.subtype) ↔ curved Q = ⊤ := by
  obtain ⟨g,-⟩ := q.presentation s
  haveI := g.discrete
  haveI := s.compact
  haveI := g.full
  refine ⟨full_of_finite_periods,fun h => ?_⟩
  obtain ⟨Y,_,_,_,p,u,c,_,_⟩ := q.universal s h
  haveI := u.compact
  obtain ⟨e⟩ := q.sheets_on_cover s c.metric.1 c.metric.2.1 (q.expo 0)
  haveI := Fibre.finite c.metric (q.expo 0)
  exact Finite.of_equiv (p ⁻¹' {q.expo 0}) e.symm

theorem Restricted.degree_iff {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {p : Y → X} (onto : Function.Surjective p) (c : IsCoveringMap p) (x : X) :
    (Finite {y // p y = x} ↔ curved Q = ⊤) ∧
    (curved Q = ⊤ → Nat.card {y // p y = x} =
      Nat.card (Λ ⧸ (corootSpan Q).comap Λ.subtype)) := by
  obtain ⟨e⟩ := q.sheets_on_cover s onto c x
  exact ⟨(Equiv.finite_iff e.symm).trans (q.finite_periods_iff s),fun _ => Nat.card_congr e.symm⟩

end
end PolarHeat.Riemann
