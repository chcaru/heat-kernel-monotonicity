/-
The coordinate-order lemma for the Riemannian heat kernel in any restricted presentation.
-/
import PolarHeat.SimplexDerivatives
import PolarHeat.RestrictedOrder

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

theorem Restricted.simplex (c : Ordered.Coordinates m V)
    (h : Ordered.Conditions c Λ (jac Q (fun i => Module.finrank ℝ (q.J.root i)))
      (fun t x => K t (q.expo 0) (q.expo (q.J.axis x)))) :
    Ordered.Nonincreasing c (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) ∧ Strict K := by
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨g,hp,hx,hg,-,d⟩ := q.presentation s
  obtain ⟨p⟩ := s.resolved k
  have he : (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) = onFlat g.T K := by
    funext t x
    simp only [onFlat,hp,hx,Function.comp_apply]
  rw [he] at h ⊢
  obtain ⟨hc,ht⟩ := h.order (p.spectrum g.D) hg.central q.J.rank (d k).polar
  exact ⟨Ordered.normalized_order hc,ht⟩

theorem Restricted.panels {f : Fin (m+1) → V} (h : PanelTests f Λ Q) :
    Ordered.Compared f (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) ∧
    JacobianSigns f (jac Q (fun i => Module.finrank ℝ (q.J.root i))) ∧ Strict K := by
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨g,hp,hx,hg,-,d⟩ := q.presentation s
  obtain ⟨p⟩ := s.resolved k
  have ht := Ordered.tested (p.spectrum g.D) (d k).polar h
  refine ⟨?_,panel_signs h hg.central.positive q.J.rank,ht.2⟩
  have he : (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) = onFlat g.T K := by
    funext t x
    simp only [onFlat,hp,hx,Function.comp_apply]
  rw [he]
  exact ht.1

end
end PolarHeat.Riemann
