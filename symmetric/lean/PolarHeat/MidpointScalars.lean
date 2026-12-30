/-
The full scalar conclusion for all active components of a coset-minimal simple facet in a compact symmetric manifold.
-/
import PolarHeat.ManifoldBisector
import PolarHeat.ComponentRootMoment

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

open Classical in
theorem Restricted.midpoint (hi : InfinitelyOften K)
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hm : InCell (corootSpan Q) z) :
    (∀ i, 0 < Curved.kappa Q i ∧ ∀ v ∈ block Q i,
      ∑ j ∈ Finset.univ.filter (linked Q i), ((Q j).m * ⟪(Q j).a,v⟫) • (Q j).a =
        Curved.kappa Q i • v) ∧
    (∀ v ∈ (curved Q)ᗮ, curvature Q v = 0) ∧
    ∃ r : ℝ, 0 ≤ r ∧ curvature Q z = r • z ∧
      (∀ i, z ∉ (block Q i)ᗮ → Curved.kappa Q i = r) ∧
      (z ∉ ((curved Q)ᗮ)ᗮ → 0 = r) := by
  obtain ⟨g,_,_,hc,_,_⟩ := q.presentation s
  have p := hc.central.periods
  exact ⟨fun i => ⟨(Curved.eigen p g.weyl i).1,fun _ hv => Curved.component p g.weyl hv⟩,
    fun _ hv => Curved.zero hv,Curved.common p g.weyl (q.midpoint_normal s k hi h hm)⟩
end
end PolarHeat.Riemann
