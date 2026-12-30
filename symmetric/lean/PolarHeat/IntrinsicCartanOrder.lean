/-
Cover the proper quotients and the coroot case separately, including finite exceptions and a fixed geodesic.
-/
import PolarHeat.FullCorootIndex
import PolarHeat.IntrinsicUpstairs
import PolarHeat.CorootClassification
import PolarHeat.IrreducibleRise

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
theorem Restricted.exclusion (c : Cartan Q) (hn : ¬ c.Listed Λ) :
    {t | Good K t}.Finite ∧ FixedRise K := by
  by_cases he : Λ = corootSpan Q
  · exact (q.coroot s k c he).2 hn
  haveI := s.compact
  obtain ⟨g,_,heq,hc,ha,_⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨τ,_,w,tr⟩ := Deck.coroot_transversal hc.central (Cartan.excluded_span q.simple hn)
  have u := q.upstairs s heq le_rfl tr
  have b : BlockTheory g c := ⟨fun _ => u,fun eq => (he eq).elim⟩
  obtain ⟨hf,hr⟩ := b.failure hc.central ha (s.canonical k) hn
  exact ⟨hf,s.fixed k hr⟩

include q in
/-- The complete time classification for each Cartan presentation,
including the nontrivial quotient cases. -/
theorem Restricted.cartan (c : Cartan Q) :
    Equivalent K (c.Listed Λ) ∧ (¬ c.Listed Λ → {t | Good K t}.Finite ∧ FixedRise K) := by
  have m : Classification K (c.Listed Λ) :=
    ⟨(q.order s k c).2.1,fun hn => (q.exclusion s k c hn).1⟩
  exact ⟨equivalent_of_tfae m.equivalent,q.exclusion s k c⟩
end
end PolarHeat.Riemann
