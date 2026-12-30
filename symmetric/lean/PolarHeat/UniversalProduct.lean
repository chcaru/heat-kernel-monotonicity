/-
Unwrap only the Euclidean part. The universal covering space is an actual metric product with a marked flat.
-/
import PolarHeat.LiftedComponents
import PolarHeat.ProjectedTransvections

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

def leaf (i : Index Q Λ) : m.Lift i := Classical.choice (m.component i)

abbrev Space := PiLp 2 (fun i => (m.leaf i).N)

def project : m.Space → m.Y := m.factors.product.down (fun i => (m.leaf i).p)

def map : m.Space → X := m.p ∘ m.project

def chart (x : V) : m.Space :=
  WithLp.toLp 2 fun i => (m.leaf i).axis (i.val.orthogonalProjectionOnto x)

theorem chart_project (x : V) : m.project (m.chart x) = m.axis x := by
  apply m.factors.product.e.injective
  funext i
  rw [project,MetricProduct.e_down,m.factors.coordinates]
  exact (m.leaf i).projects _

theorem simply_connected : SimplyConnectedSpace m.Space :=
  MetricProduct.simply_connected (fun i => (m.leaf i).simple)

theorem covering : Covering m.map := by
  obtain ⟨B,_,_,_,_,_,s,_⟩ := m.up
  obtain ⟨C,_,_,_,_,_,u,_⟩ := m.down
  obtain ⟨R⟩ := s.reflections
  obtain ⟨T⟩ := u.reflections
  haveI := s.compact
  haveI := u.compact
  have h : Covering m.project :=
    m.factors.product.covering (fun i => (m.leaf i).cover) R.joined
  exact h.comp (m.cover.covering T.joined R.joined)

end CompactModel
end
end PolarHeat.Riemann
