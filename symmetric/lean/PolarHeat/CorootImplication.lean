/-
Intrinsic four-way equivalence, finite exceptions and a fixed segment from Lemma 11.1 at coroot periods.
-/
import PolarHeat.RestrictedCorrection
import PolarHeat.CorootEdgeTest
import PolarHeat.RestrictedOrder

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

open Stratum

theorem Restricted.of_formula (c : Cartan Q) (hq : Λ = corootSpan Q)
    (p : ∀ a d, Line Q a d →
      Formula Q (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) a d) :
    Equivalent K (c.Listed Λ) ∧ (¬c.Listed Λ → {t | Good K t}.Finite ∧ FixedRise K) := by
  subst Λ
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨g,hp,hc,_,_,hd⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨u⟩ := (hd k).spectral
  have a := u.spectrum g.D
  have he : (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) = onFlat g.T K := by
    funext t z
    rw [onFlat,hp,hc]
    rfl
  have hi := q.star_flow s k rfl
  rw [he] at hi p
  have hf (hn : ¬ c.Listed (corootSpan Q)) : (timesOf K).Finite := by
    rw [a.times]
    exact c.finite_of_formula hi a.regular.1 hn p
  obtain ⟨_,ho,hl⟩ := q.order s k c
  have m : Classification K (c.Listed (corootSpan Q)) := ⟨ho,hf⟩
  exact ⟨equivalent_of_tfae m.equivalent,fun hn => ⟨hf hn,(hl rfl).2 hn⟩⟩
end
end PolarHeat.Riemann
