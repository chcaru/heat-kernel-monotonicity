/-
Exact endpoint rule, even periods, independence and dimensions on every sphere component.
-/
import PolarHeat.SphereDimension
import PolarHeat.IndependentComponents
import PolarHeat.ManifoldSingles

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

open Deck.Flips

theorem Restricted.sphere_graph (hi : InfinitelyOften K) (ha : isolated Q i) :
    (∀ j ∈ Flips.component Q Λ i, isolated Q j ∧
      ‖axis Q i‖^2 = ‖axis Q j‖^2 ∧ (axis Q i ∈ Λ ↔ axis Q j ∈ Λ) ∧
      axis Q i - axis Q j ∈ Λ) ∧
    (∀ n : ι → ℤ, (∑ j ∈ Flips.component Q Λ i, n j • axis Q j) ∈ Λ ↔
      axis Q i ∈ Λ ∨ Even (∑ j ∈ Flips.component Q Λ i, n j)) ∧
    (∀ z ∈ Λ, Flips.project Q Λ i z ∈ Λ ∧ z - Flips.project Q Λ i z ∈ Λ) ∧
    (axis Q i ∉ Λ → ∀ j ∈ Flips.component Q Λ i, (Q i).m = (Q j).m ∧ (i ≠ j →
      ∀ y, Nearest Λ (mid (axis Q i + axis Q j)) y ↔ y = 0 ∨ y = axis Q i + axis Q j)) := by
  obtain ⟨_,_,_,hc,_⟩ := q.presentation s
  have p := hc.central.periods
  exact ⟨fun _ hj => (component_iff.mp hj).component p ha,
    component_parity p ha,fun _ hz => independent p ha (q.singles s k hi) hz,
    fun hn _ hj => q.sphere_dimension s k hi ha hn (component_iff.mp hj)⟩
end
end PolarHeat.Riemann
