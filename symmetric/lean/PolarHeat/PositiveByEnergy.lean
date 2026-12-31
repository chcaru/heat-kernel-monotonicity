/-
Apply the energy proof to all positive forms and hence to every positive Cartan row.
-/
import PolarHeat.EnergyStrict
import PolarHeat.NormalizeFrame
import PolarHeat.IrreducibleTable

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

theorem Restricted.positive_energy (h : PositiveForm Q Λ) :
    ∃ (m : ℕ) (c : Ordered.Coordinates m V), (∀ x, c.simplex x → InCell Λ x) ∧
    Ordered.Compared c.axes (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) ∧
    ∀ t, 0 < t → StrictlyDecreases (K t) := by
  obtain ⟨_,_,p⟩ := h.tests
  obtain ⟨c,he,-⟩ := Chamber.normalize_frame p.frame p.span
  rw [← he] at p
  haveI := s.compact
  obtain ⟨g,-⟩ := q.presentation s
  haveI := g.discrete
  exact ⟨_,c,fun _ hx => Chamber.simplex_nearest p hx,q.energy_strict s k c p⟩

include q in
theorem Restricted.listed_energy (C : Cartan Q) (h : C.Listed Λ) :
    ∀ t, 0 < t → StrictlyDecreases (K t) := by
  haveI := s.compact
  obtain ⟨_,_,_,g,-⟩ := q.presentation s
  obtain ⟨_,_,_,_,hm⟩ := q.positive_energy s k (C.positive g.central h)
  exact hm
end
end PolarHeat.Riemann
