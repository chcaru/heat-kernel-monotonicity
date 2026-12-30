/-
Characterize the points of the universal cover fixed by the connected transvection isotropy.
-/
import PolarHeat.ProductIsotropy
import PolarHeat.UniversalFibre
import PolarHeat.CorootCoordinates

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

def symmetry : m.Space → m.Space ≃ᵢ m.Space :=
  PointReflections.product (fun i => (m.leaf i).symmetry)

theorem reflections : PointReflections m.symmetry :=
  PointReflections.assembled (fun i => (m.leaf i).mirrors)

theorem fixed (y : m.Space)
    (hy : ∀ u ∈ connectedIsotropy m.symmetry (m.chart 0), u y = y) :
    ∃ z ∈ coweights Q, m.chart z = y := by
  have hx (i : Index Q Λ) :
      ∃ v ∈ coweights (rootsIn Q i.val), (m.leaf i).axis v = y i := by
    apply (m.leaf i).action.fixed
    have h := PointReflections.fixed_component (fun j => (m.leaf j).mirrors)
      (m.chart 0) i y hy
    change ∀ v ∈ connectedIsotropy (m.leaf i).symmetry
      ((m.leaf i).axis (i.val.orthogonalProjectionOnto 0)), v (y i) = y i at h
    rwa [map_zero] at h
  choose v hv he using hx
  refine ⟨∑ i, (v i).val, m.factors.split.coweight.mpr (fun i => ?_),?_⟩
  · rw [m.factors.split.assemble]
    exact hv i
  ext i
  exact (congrArg (m.leaf i).axis (m.factors.split.assemble v i)).trans (he i)

end CompactModel
end
end PolarHeat.Riemann
