/-
Intrinsic E-series exclusion and the independent tests on the first heat layer.
-/
import PolarHeat.AllExceptionalTests
import PolarHeat.IntrinsicCartanOrder
import PolarHeat.IntrinsicPolarSpectrum
import PolarHeat.ProbabilityLayer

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

include q
theorem Restricted.exceptional_classification {n : ℕ} {a : Fin n → V} {r m : ℝ}
    (t : ESeries n) (g : Exceptional.Diagram r a) (h : Exceptional.Restricted r m a Q) :
    {t | Good K t}.Finite ∧ FixedRise K := by
  haveI := s.compact
  obtain ⟨u,_,_,hc,ha,_⟩ := q.presentation s
  have ht := q.cartan s k (.exceptional t g h)
  refine ⟨(ht.2 (by exact fun h => h)).1,s.fixed k ?_⟩
  haveI := u.discrete
  haveI := u.full
  haveI : Nonempty X := ⟨u.T.pole⟩
  obtain ⟨τ,D,law,he⟩ := ha.bands hc.central (s.canonical k)
  have hv := g.test_all h t law
  apply hv.metric (M := u.M) (D.regular law.periodic)
  exact fun t hp => ⟨1,one_pos,by simpa using he t hp⟩
end
end PolarHeat.Riemann
