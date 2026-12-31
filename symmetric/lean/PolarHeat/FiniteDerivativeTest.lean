/-
A common first derivative test on each excluded symmetric space. This consequence follows independently from finiteness and separation.
-/
import PolarHeat.SegmentSampleSeparation
import PolarHeat.SmoothMetricRay
import PolarHeat.IntrinsicClassification
import PolarHeat.StrictAtPole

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

open Real
variable {o x y : X} {c : ℝ → X} {a b : ℝ}

open Finset

def FixedTest (K : ℝ → X → X → ℝ) (c : ℝ → X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w u : I → ℝ),
    (∀ i, u i ∈ Set.Ioo (0:ℝ) 1) ∧
    (∀ t, Good K t → ∑ i, w i * deriv (fun v => K t (c 0) (c v)) (u i) = 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ i, w i * deriv (fun v => K t (c 0) (c v)) (u i) < 0

theorem Symmetric.fixed_test (hn : ¬Listed X) (hg : Geodesic a c)
    (hc : Segment c) (hd : 0 < dist (c 0) (c 1)) : FixedTest K c :=
  (s.separate k hc (s.smooth_ray hg) hd).test ((s.classification k).finite hn)

theorem Symmetric.fixed_test_at (hn : ¬Listed X) (o : X) :
    ∃ c : ℝ → X, c 0 = o ∧ Geodesic (dist o (c 1)) c ∧ Segment c ∧
      0 < dist o (c 1) ∧ FixedTest K c := by
  have f := (s.classification k).finite hn
  have h : ∃ t, 0 < t ∧ ¬Good K t := by
    by_contra! h
    exact Set.Ioi_infinite (0:ℝ) (f.subset fun t ht => h t ht)
  obtain ⟨t,ht,n⟩ := h
  obtain ⟨γ,e,g,hc,d,_⟩ := s.interval_at k o ht n
  exact ⟨γ,e,g,hc,d,s.fixed_test k hn g hc (by rwa [e])⟩
end
end PolarHeat.Riemann
