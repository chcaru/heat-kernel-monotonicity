/-
Every lift of the pole is on the product flat, with period determined by the original exponential.
-/
import PolarHeat.UniversalProduct

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CompactModel
variable (m : CompactModel X Q Λ)
attribute [local instance] CompactModel.metric MarkedProduct.metric
attribute [local instance] UniversalLeaf.metric

theorem through (y : m.Y) (hy : m.p y = m.p (m.axis 0)) : ∃ x, m.axis x = y := by
  obtain ⟨B,_,_,_,_,_,s,q,hq⟩ := m.up
  obtain ⟨C,_,_,_,_,_,u,_⟩ := m.down
  obtain ⟨R⟩ := s.reflections
  obtain ⟨d⟩ := q.central_action s R
  obtain ⟨D,h,_⟩ := q.classify_cover s R d u m.cover
  rw [hq] at hy ⊢
  obtain ⟨v,hv,rfl⟩ := (h.fibers _ y).mp hy
  exact ⟨v,(d.translates (h.upper hv)).symm⟩

theorem on_axis (x : V) : m.map (m.chart x) = m.map (m.chart 0) ↔ x ∈ Λ := by
  obtain ⟨B,_,_,_,_,_,s,q,hq⟩ := m.down
  change (m.p ∘ m.project) (m.chart x) = _ ↔ _
  simp only [map,Function.comp_apply,m.chart_project]
  change (m.p ∘ m.axis) x = (m.p ∘ m.axis) 0 ↔ _
  rw [hq,Function.comp_apply,Function.comp_apply,map_zero]
  exact q.periods x

theorem through_zero (y : m.Space) (hy : m.map y = m.map (m.chart 0)) :
    ∃ z ∈ Λ, m.chart z = y := by
  have hp := hy
  simp only [map,Function.comp_apply,m.chart_project] at hp
  obtain ⟨x,hx⟩ := m.through (m.project y) hp
  have hh (i) : ∃ v, (m.leaf i).axis v = y i := by
    rcases (m.leaf i).shape with h|h
    · exact h.2.2 _
    have hj := congrArg (fun u => m.factors.product.e u i) hx
    rw [m.factors.coordinates,project,MetricProduct.e_down] at hj
    exact ⟨_,h.2.2.2.2.injective (((m.leaf i).projects _).trans hj)⟩
  choose v hv using hh
  let z : V := ∑ i, (v i).val
  have he : m.chart z = y := by
    ext i
    exact (congrArg (m.leaf i).axis (m.factors.split.assemble v i)).trans (hv i)
  exact ⟨z,(m.on_axis z).mp (by rw [he];exact hy),he⟩

end CompactModel
end
end PolarHeat.Riemann
