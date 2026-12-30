/-
The singles-and-equal-radius-pairs subgroup, intrinsically for every restricted coordinate choice.
-/
import PolarHeat.CoupledAlternative
import PolarHeat.IntrinsicSeparation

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

variable {H : Submodule ℤ V} {i j : ι} {ξ : V}

theorem Restricted.singles (hi : InfinitelyOften K) : Λ = singlesAndPairs Q Λ := by
  by_cases hf : curved Q = ⊤
  · exact Classical.byContradiction fun hn =>
      infinitely_iff.mp hi (q.coupled_cut s k hf hn).1
  exact le_antisymm ((q.sectors s k hi).paired.generated.le.trans allowed_sub) equal_sub
end
end PolarHeat.Riemann
