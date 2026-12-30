/-
All the nonsplit spheres in one component have the same dimension, by midpoint scalarity.
-/
import PolarHeat.LabelCell
import PolarHeat.MidpointScalars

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

variable {H : Submodule ℤ V} {i j : ι} {ξ : V}

open Deck.Flips

theorem Restricted.sphere_dimension (hi : InfinitelyOften K)
    (ha : isolated Q i) (hn : axis Q i ∉ Λ) (hj : Together Q Λ i j) :
    (Q i).m = (Q j).m ∧ (i ≠ j →
      ∀ y, Nearest Λ (mid (axis Q i + axis Q j)) y ↔ y = 0 ∨ y = axis Q i + axis Q j) := by
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  have p := hc.central.periods
  rcases hj.adjacent p with rfl|a
  · exact ⟨rfl,fun h => (h rfl).elim⟩
  have hb := a.midpoint p hn
  obtain ⟨b,_,h,_,_⟩ := (q.midpoint s k hi hb (a.in_cell hc.central g.weyl)).2.2
  have ht : touched Q (axis Q i + axis Q j) i := by
    rw [touched,inner_add_right,p.eval,axis_orth a.right a.ne]; norm_num
  have ht' : touched Q (axis Q i + axis Q j) j := by
    rw [touched,inner_add_right,p.eval,axis_orth ha a.ne.symm]; norm_num
  have he := (ha.rate ht h).trans (a.right.rate ht' h).symm
  rw [a.length] at he
  exact ⟨mul_right_cancel₀ (p.pos_sq _).ne' he,fun _ => hb⟩
end
end PolarHeat.Riemann
