/-
The exact component classification starting with the flip graph alone.
-/
import PolarHeat.ManifoldLargeComponent
import PolarHeat.SphereGraphPeriods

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

theorem Restricted.component_rule (hn : 2 ≤ Fintype.card ι) :
    Equivalent K (Fintype.card ι = 2 ∧ ∀ j, (Q j).m = (Q i).m) := by
  unfold Equivalent
  tfae_have 1 ↔ 2 := List.TFAE.out (s.classification k) 0 1
  tfae_have 2 ↔ 4 := List.TFAE.out (s.classification k) 1 3
  tfae_have 3 → 2 := by
    rintro ⟨ht,hm⟩
    let e : Fin (1+1) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,ht])
    obtain ⟨_,hp,-,hl,hw⟩ := q.parity_block s h ha hc hs e hm
    exact (q.sphere_pair s k hw hp hl).2.2.2.2
  tfae_have 4 → 3 := by
    intro h₀
    have hm (j) := (q.sphere_dimension s k h₀ ha hs (hc j)).1.symm
    refine ⟨?_,hm⟩
    by_contra he
    exact infinitely_iff.mp h₀ (q.large_component s k h ha hc hs (by omega) hm).1
  tfae_finish
end
end PolarHeat.Riemann
