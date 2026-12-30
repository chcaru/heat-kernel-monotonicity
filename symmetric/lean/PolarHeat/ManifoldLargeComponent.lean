/-
A whole component on at least three equal-dimensional factors has a fixed rising segment.
-/
import PolarHeat.ManifoldSphereBlock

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

theorem Restricted.large_component (hn : 3 ≤ Fintype.card ι) (hm : ∀ j, (Q j).m = (Q i).m) :
    {t | Good K t}.Finite ∧ FixedRise K := by
  let n := Fintype.card ι - 1
  let e : Fin (n+1) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; unfold n; omega)
  obtain ⟨m,hp,-,hl,hw⟩ := q.parity_block s h ha hc hs e hm
  exact q.sphere_failure s k hw (by exact_mod_cast hp) hl (by unfold n; omega)
end
end PolarHeat.Riemann
