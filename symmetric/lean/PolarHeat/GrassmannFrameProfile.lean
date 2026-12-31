/-
The universal radial values on any metric copy of the oriented Grassmannian.
-/
import PolarHeat.GrassmannFrameHeat
import PolarHeat.GrassmannHeatExistence
import PolarHeat.ClassicalWalk

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open Riemann MeasureTheory
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {Y Z : Type} [MetricSpace Y] [ChartedSpace (odd s) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)]

variable {W : Type} [MetricSpace W] {P : Ordered s → W}
    {G : ℝ → plane s → ℝ} {H : ℝ → W → W → ℝ}

def angles (x : plane s) := ordered (axes s (fun i => π * coord x i))

theorem coordinates {q : Form s Y} (h : Oriented q) :
    ∃ Q : Ordered s → Y, Framed (1/8) Q ∧ ∀ x, Q (angles x) = q.expo (q.J.axis x) := by
  obtain ⟨e,d,a⟩ := h
  obtain ⟨Q,b,l⟩ := d.framed
  refine ⟨Q,b,fun x => ?_⟩
  rw [angles,← a,l]

theorem Occurs.profile [CompactSpace W] (h : Occurs s G)
    (a : Framed (1/8) P) (j : Canonical H) :
    (∀ t, 0 < t → ∀ x, H t (P (angles 0)) (P (angles x)) = G t x) ∧
      {t | Good H t}.Finite ∧ FixedRise H := by
  obtain ⟨Y,_,_,_,q,_,_,μ,K,m,_,_,_,o,k,f,z,rfl⟩ := h
  obtain ⟨Q,b,l⟩ := coordinates o
  haveI := m.compact
  obtain ⟨u,v,w⟩ := b.transfer a (m.canonical k) j
  refine ⟨fun t ht x => ?_,v f,w z⟩
  rw [u t ht,l,l,map_zero]

end Flat

end
end PolarHeat.ThreePlane
