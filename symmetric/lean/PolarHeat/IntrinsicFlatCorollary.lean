/-
The maximal-flat implication for an unbounded sequence or infinitely many distinct good times.
-/
import PolarHeat.AllMaximalFlats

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

theorem Symmetric.maximal_flats (hi : InfinitelyOften K) : AllFlats X := by
  haveI := s.connected
  obtain ⟨W,_,_,_,J,_,P,L,p,_⟩ := s.factors_at (Classical.arbitrary X)
  exact p.flat_order s (p.flat_periods s k hi)

theorem Symmetric.flat_corollary (hl : ArbitrarilyLate K) : AllFlats X :=
  s.maximal_flats k (((s.classification k).out 0 3).mp hl)

end
end PolarHeat.Riemann
