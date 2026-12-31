/-
Strict decrease from the positive-part energy proof, folding once for each full radius.
-/
import PolarHeat.BumpComparison
import PolarHeat.OrderedRays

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

theorem Restricted.energy_strict (c : Ordered.Coordinates m V) (p : PanelTests c.axes Λ Q) :
    Ordered.Compared c.axes (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) ∧
    ∀ t, 0 < t → StrictlyDecreases (K t) := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  haveI := s.compact
  haveI := k.volume.1
  have hh := q.energy_order s k c p
  refine ⟨hh,fun t ht => ?_⟩
  obtain ⟨g,hp,hx,-⟩ := q.presentation s
  obtain ⟨u⟩ := s.resolved k
  have he : (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) = onFlat g.T K := by
    funext t x
    simp only [onFlat,hp,hx,Function.comp_apply]
  have hg := ((u.spectrum g.D).regular.1.smooth t ht).continuous
  apply (u.spectrum g.D).strict ht
  rw [← he] at hg ⊢
  apply Chamber.rays hh p ht hg
  intro w hw _ x
  have h₀ : w.linear * w.linear = 1 := by ext y;exact w.invol y
  exact (q.extra s k _ (ClassicalType.mass_extra q.simple q.J.rank
    (p.invariant w hw) h₀ (p.allowed w hw).2)).2.1 t ht x
end
end PolarHeat.Riemann
