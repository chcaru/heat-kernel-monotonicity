/-
End-to-end signed-coordinate classification and late rise from the actual heat spectrum.
-/
import PolarHeat.AllSignedTests
import PolarHeat.GeometricBTie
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
theorem Restricted.signed_classification {n : ℕ} {f : Fin (n+1) → V} {r m u l : ℝ}
    (h : ClassicalType.Family r u l m f Q) :
    Equivalent K (ClassicalType.Listed f u l Λ) ∧
      (¬ClassicalType.Listed f u l Λ → {t | Good K t}.Finite ∧ FixedRise K) := by
  haveI := s.compact
  obtain ⟨g,_,_,hc,ha,hk⟩ := q.presentation s
  have ht := q.cartan s k (.signed h)
  refine ⟨ht.1,fun hn => ⟨(ht.2 hn).1,s.fixed k ?_⟩⟩
  haveI := g.discrete
  haveI := g.full
  haveI : Nonempty X := ⟨g.T.pole⟩
  obtain ⟨τ,D,law,he⟩ := ha.bands hc.central (s.canonical k)
  haveI := (hk k).probability
  obtain ⟨B⟩ := (hk k).spectral
  have h₀ := D.normalized g.T.pole B.kernel he
  have hv : NormalRise Λ D.profile := by
    refine h.test_all law h₀ ?_ hn
    rintro rfl rfl
    exact q.B_tie s h
  apply hv.metric (M := g.M) (D.regular law.periodic)
  exact fun t hp => ⟨1,one_pos,by simpa using he t hp⟩
end
end PolarHeat.Riemann
