/-
Affine orbits, intrinsic distances and minimizing segments in every flat presentation.
-/
import PolarHeat.AffineWeyl
import PolarHeat.RestrictedSegments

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

variable {D : Submodule ℤ V}

open Harmonic Dynkin Harmonic.Alcove

/-- The prescribed flat realizes the metric cell and all its affine Weyl orbits. -/
structure FlatChambers (Q : ι → Factor V) (Λ : Submodule ℤ V) (a : V → X) : Prop where
  central : CentralForm Q Λ
  regular : ∃ u, Oriented Q u
  generated : ∀ F, Generated Q F ↔
    ∃! p : group Q × ↥(corootSpan Q), ∀ x, F x = p.1.val x + p.2.val
  domains : ∀ u, Oriented Q u → ∀ x, ∃! y, Closed Q u y ∧ ∃ F, Generated Q F ∧ F x = y
  represents : ∀ c, Segment c → ∃ (e : X ≃ᵢ X) (x : V), e (a 0) = c 0 ∧ InCell Λ x ∧
    ‖x‖ = dist (c 0) (c 1) ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, c t = e (a (t • x))
  minimizes : ∀ x, Segment (fun t : ℝ => a (t • x)) ↔ InCell Λ x
  between : ∀ x y, dist (a y) (a x) = ‖x-y‖ ↔ InCell Λ (x-y)
  core : Λ = corootSpan Q → ∀ u, Oriented Q u → ∀ x, Closed Q u x →
    ∀ y, Closed Q u y → dist (a y) (a x) = ‖x-y‖

include s in
theorem Restricted.chambers : FlatChambers Q Λ (q.expo ∘ q.J.axis) := by
  haveI := s.compact
  obtain ⟨g,_,_,h,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  have p := h.central
  have f := arrangement p g.weyl
  haveI := Deck.discrete_subgroup p.lower
  haveI := group.finite p
  refine ⟨p,f.orient,fun F => generated_iff f,?_,?_,q.minimizes s,q.between s,?_⟩
  · intro u hu x
    simpa only [← generated_orbit f] using fundamental hu x
  · intro c hc
    simpa only [Function.comp_apply,map_zero] using q.represent s hc
  intro he u hu x hx y hy
  apply (q.between s x y).mpr
  rw [he]
  exact difference hu hx hy

end
end PolarHeat.Riemann
