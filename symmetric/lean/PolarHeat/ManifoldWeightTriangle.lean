/-
The full type A triangle, the inactive-sheet tie, and the three fixed endpoint tests.
-/
import PolarHeat.ManifoldCriticalShell
import PolarHeat.CyclicInactiveSheet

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

open TypeA in
theorem Restricted.weight_triangle {n : ℕ} {e : Fin n → V} {r m : ℝ} {i j : Fin n}
    (h : TypeA.Family r m e Q) (hL : Λ = weights e) (hij : i ≠ j) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    let x := triangle e i j
    let b := ((n:ℝ)-1)*(((n:ℝ)-1)/((n:ℝ)+1))^(n-2)
    x = (1/(n:ℝ)) • e i + ((1-1/(n:ℝ))/2) • (e i+e j) ∧
    (∀ u v, ⟪root r e u v,x⟫ < 1) ∧
    (∀ z, Nearest Λ x z ↔ z = 0 ∨ z = e i ∨ z = e i + e j) ∧
    (∀ z, Nearest Λ x z → InCell (coroots e) (x-z) ∧ Single (coroots e) (x-z)) ∧
    (∃ z ∈ Λ, ‖x‖ < ‖x-z‖ ∧ InCell (coroots e) (x-z) ∧ ¬Single (coroots e) (x-z)) ∧
    (amp Q (x-e i) / amp Q x = b ^ (m/2) ∧ 1 < b ∧ 1 < b ^ (m/2) ∧ 2/((n:ℝ)-1) < 1) ∧
    (∀ c, Nearest Λ x c → ∀ t, Good K t →
      HasDerivAt (fun u : ℝ => G t (u • (x-c))) 0 1) ∧ {t | Good K t}.Finite ∧
    ∃ c, Nearest Λ x c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, d ≠ 0 ∧
      HasDerivAt (fun u : ℝ => G t (u • (x-c))) d 1 := by
  classical
  subst Λ
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  haveI := g.discrete
  have d := h.model hc.central
  have ht := h.weight_triple hij
  have hl := h.triangle_location hij
  have he : compactPeriods Q (weights e) = coroots e :=
    (compact_of_full (h.full_span hc.central.toSimple)).trans (h.lattice hc.central.toSimple)
  rw [← he] at hl
  have hs := q.critical_shell s k ht.contact hl (d.triangle_obstruction hij)
  exact ⟨by unfold triangle;module,h.triangle_width hij,ht.points,
    fun _ => h.active_single hij,h.inactive_tie hij,d.weight_ratio hij,hs⟩
end
end PolarHeat.Riemann
