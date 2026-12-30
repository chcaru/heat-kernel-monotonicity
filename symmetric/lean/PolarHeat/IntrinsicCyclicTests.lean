/-
Type A classification by degree, with the fixed complete geodesic obtained from the explicit tests.
-/
import PolarHeat.AllCyclicTests
import PolarHeat.CyclicListed
import PolarHeat.IntrinsicCartanOrder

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
theorem Restricted.cyclic_classification {n : ℕ} {e : Fin n → V} {r m : ℝ}
    (h : TypeA.Family r m e Q) :
    Equivalent K (n = 4 ∧ TypeA.index e Λ = 2) ∧
      (¬ (n = 4 ∧ TypeA.index e Λ = 2) → {t | Good K t}.Finite ∧ FixedRise K) := by
  haveI := s.compact
  obtain ⟨g,_,_,hc,ha,_⟩ := q.presentation s
  have ht := q.cartan s k (.a h)
  rw [h.listed hc.central] at ht
  refine ⟨ht.1,fun hn => ⟨(ht.2 hn).1,s.fixed k ?_⟩⟩
  exact ha.rise hc.central (s.canonical k) fun _ law => h.test_all law hn
end
end PolarHeat.Riemann
