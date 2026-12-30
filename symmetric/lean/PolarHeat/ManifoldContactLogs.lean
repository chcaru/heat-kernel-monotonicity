/-
Logarithmic limits on the intrinsic flat using only the minimizing sheets.
-/
import PolarHeat.ManifoldCutRate
import PolarHeat.ContactLogLimit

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

open Deck
variable {z v : V}
include q

open Real Geometry Module

theorem Restricted.contact_logs {x : V} {S : Finset V}
    (h : Location Λ (compactPeriods Q Λ) x S) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    (∀ v : V, Tendsto (fun t => 2*t * fderiv ℝ (log ∘ G t) x v)
      (𝓝[>] (0:ℝ)) (𝓝 ((∑ c ∈ S, -⟪x-c,v⟫ * amp Q (x-c)) / ∑ c ∈ S, amp Q (x-c)))) ∧
    ∀ v : V, (∀ c ∈ S, ⟪x-c,v⟫ = 0) →
      Tendsto (fun t => fderiv ℝ (log ∘ G t) x v)
        (𝓝[>] (0:ℝ)) (𝓝 ((∑ c ∈ S, amp Q (x-c) * ampSlope Q (x-c) v) / ∑ c ∈ S, amp Q (x-c))) := by
  haveI := s.compact
  obtain ⟨g,ha,he,hc,_,hp⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨_,_,W,tr,_⟩ := Deck.sheets hc.central
  have u := q.upstairs s he le_sup_left tr
  haveI := k.volume.1
  obtain ⟨p⟩ := (hp k).spectral
  have ht := (p.spectrum g.D).regular.1
  have hm := u.mixed tr.sub (s.canonical k)
  have eq : onFlat g.T K = fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w)) := by
    funext t w
    rw [onFlat,ha,he]
    rfl
  rw [eq] at ht hm
  have hb := q.flat_facts s k
  exact hm.contact_logs h (fun _ ht => (hb _ ht).1) (fun _ ht => (hb _ ht).2.2 x)
end
end PolarHeat.Riemann
