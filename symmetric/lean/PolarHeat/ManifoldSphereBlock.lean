/-
The actual multiplicity is a positive integer and the graph forces the whole parity lattice.
-/
import PolarHeat.ComponentWeights
import PolarHeat.ManifoldSphereExclusion
import PolarHeat.ManifoldTurnedPair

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
open Harmonic
variable {τ : Type} {D : Spectrum V τ} {x z : V}

open ClassicalType ClassicalType.Spheres
variable {n : ℕ} {r u : ℝ} {f : Fin (n+1) → V}

open Deck Deck.Flips
variable {i : ι} (h : curved Q = ⊤) (ha : isolated Q i) (hc : ∀ j, Together Q Λ i j)
    (hs : axis Q i ∉ Λ)
include h ha hc hs

omit k [MeasurableSpace X] [BorelSpace X] in
theorem Restricted.parity_block (e : Fin (n+1) ≃ ι) (hm : ∀ j, (Q j).m = (Q i).m) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) = (Q i).m ∧ Λ = even (axis Q ∘ e) ∧
      ClassicalType.Weights (‖axis Q i‖ ^ 2) 0 (m:ℝ) (axis Q ∘ e) Q := by
  obtain ⟨_,_,_,hg,_⟩ := q.presentation s
  have p := hg.central.periods
  refine ⟨_,?_,q.J.rank i,Flips.lattice e p ha hc h hs,?_⟩
  · exact_mod_cast (q.J.rank i ▸ p.pos i : (0:ℝ) < Module.finrank ℝ (q.J.root i))
  rw [q.J.rank i]
  exact Flips.weights e p ha hc h hm
end
end PolarHeat.Riemann
