/-
The positive direction and the late-time dichotomy at the coroot lattice for every presentation.
-/
import PolarHeat.RestrictedPresentation
import PolarHeat.IntrinsicOrder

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

include q in
theorem Restricted.order (c : Cartan Q) :
    (PositiveForm Q Λ → Strict K) ∧ (c.Listed Λ → Strict K) ∧
    (Λ = corootSpan Q → (ArbitrarilyLate K ↔ c.Listed Λ) ∧ (¬c.Listed Λ → FixedRise K)) := by
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨g,-,-,hg,a,d⟩ := q.presentation s
  obtain ⟨p⟩ := s.resolved k
  have hp : PositiveForm Q Λ → Strict K := fun h => h.order (p.spectrum g.D) (d k).polar
  have hl (hc : c.Listed Λ) := hp (c.positive hg.central hc)
  refine ⟨hp,hl,?_⟩
  intro he
  have hr (hn : ¬c.Listed Λ) : FixedRise K :=
    s.fixed k (a.late hg.central (fun h => (h he).elim) (s.canonical k) hn)
  refine ⟨?_,hr⟩
  rw [late_iff]
  exact ⟨fun hh => Classical.byContradiction fun hn => hh (hr hn).bounded,
    fun hh => Classification.unbounded_of_all (hl hh)⟩

theorem Symmetric.table (ht : InTable E X) : Strict K := by
  obtain ⟨_,_,_,_,_,_,_,_,u,c,hc⟩ := ht
  exact (u.order s k c).2.1 hc
end
end PolarHeat.Riemann
