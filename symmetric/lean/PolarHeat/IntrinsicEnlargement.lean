/-
Finite groups on the actual flat, preservation of the heat evolution, and the exact folding criterion.
-/
import PolarHeat.LengthSubgroups
import PolarHeat.PositiveByEnergy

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

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

open Enlarged

theorem Restricted.enlargement {b : Fin (m+1) → V} (p : PanelTests b Λ Q) :
    let G := symmetries Q Λ (fun i => Module.finrank ℝ (q.J.root i))
    Finite G ∧ group Q ≤ G ∧ reflections b ≤ G ∧
    (∀ x, InCell Λ x ↔ ∃ T ∈ reflections b,
      ∀ t ∈ Set.Icc (0:ℝ) 1, T (t • x) ∈ region (PolarHeat.panels b)) ∧
    ∀ T ∈ G, (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis (T v))) =
      K t (q.expo 0) (q.expo (q.J.axis v))) ∧
    (∀ a : ℝ → ℝ, Continuous a → ∀ t, 0 ≤ t → ∀ v,
      action μ K (radialAt (q.expo 0) a) t (q.expo (q.J.axis (T v))) =
      action μ K (radialAt (q.expo 0) a) t (q.expo (q.J.axis v))) := by
  haveI := s.compact
  obtain ⟨g,_,_,d,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  refine ⟨finite_symmetries,weyl_le d.central g.weyl q.J.rank,generated p q.simple q.J.rank,
    fun _ => exact_fold p q.simple q.J.rank,fun T ht => ?_⟩
  have he := q.extra s k T ht
  exact ⟨he.2.1,he.2.2.1⟩
end
end PolarHeat.Riemann
