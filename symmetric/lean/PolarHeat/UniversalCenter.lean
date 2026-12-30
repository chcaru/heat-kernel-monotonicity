/-
The universal center acts by the projected coweights on each factor, with kernel the coroot group.
-/
import PolarHeat.UniversalIsotropy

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

def move (z : V) (x : m.Space) : m.Space :=
  WithLp.toLp 2 fun i =>
    (m.leaf i).action.move (i.val.orthogonalProjectionOnto z) (x i)

theorem move_free (z : V) (hz : z ∈ coweights Q) (w : V)
    (hw : w ∈ coweights Q) (x : m.Space) :
    m.move z x = m.move w x ↔ z-w ∈ corootSpan Q := by
  rw [m.factors.split.coroot]
  have hh (i : Index Q Λ) : m.move z x i = m.move w x i ↔
      i.val.orthogonalProjectionOnto (z-w) ∈ corootSpan (rootsIn Q i.val) := by
    rw [map_sub]
    exact (m.leaf i).action.free _ (project_weight _ hz) _ (project_weight _ hw) _
  exact ⟨fun h i => (hh i).mp (by rw [h]),fun h => by ext i; exact (hh i).mpr (h i)⟩

set_option maxHeartbeats 600000 in
def center : CentralAction Q (corootSpan Q) m.chart m.symmetry where
  central := ⟨m.central.toSimple,m.central.nonzero,le_rfl,fun i x hx =>
    m.central.upper i x (m.central.lower hx)⟩
  move := m.move
  iso z hz := (PointReflections.combine
    (fun i : Index Q Λ => (m.leaf i).action.isom (project_weight _ hz))).isometry
  chart z hz x := by
    ext i
    change (m.leaf i).action.move _ ((m.leaf i).axis _) =
      (m.leaf i).axis (i.val.orthogonalProjectionOnto (x+z))
    rw [map_add]
    exact (m.leaf i).action.chart _ (project_weight _ hz) _
  zero x := by
    ext i
    change (m.leaf i).action.move (i.val.orthogonalProjectionOnto 0) (x i) = x i
    rw [map_zero,(m.leaf i).action.zero]
  add z hz w hw x := by
    ext i
    change (m.leaf i).action.move _ ((m.leaf i).action.move _ _) =
      (m.leaf i).action.move (i.val.orthogonalProjectionOnto (z+w)) _
    rw [map_add]
    exact (m.leaf i).action.add _ (project_weight _ hz) _ (project_weight _ hw) _
  free := m.move_free
  reverses z hz x y := by
    ext i
    change (m.leaf i).symmetry _ ((m.leaf i).action.move _ _) =
      (m.leaf i).action.move (i.val.orthogonalProjectionOnto (-z)) _
    rw [map_neg]
    exact (m.leaf i).action.reverses _ (project_weight _ hz) _ _
  fixed := m.fixed

end CompactModel
end
end PolarHeat.Riemann
