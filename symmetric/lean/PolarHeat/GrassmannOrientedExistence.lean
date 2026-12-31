/-
Existence of the actual oriented spaces for every s positive, with their standard frame quotient and intrinsic angular distance.
-/
import PolarHeat.GrassmannDoubleCover
import PolarHeat.ManifoldGrassmannIdentification
import PolarHeat.ConnectedIrreducible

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

variable {q : Form s Y}

def Oriented (q : Form s Y) : Prop :=
  ∃ L : q.J.E ≃ₗ[ℝ] Tangent s, Describes (1/8) q.expo L ∧
    ∀ x, L (q.J.axis x) = axes s (fun i => π * coord x i)

theorem orientation (hs : 0 < s) (m : Symmetric (odd s) Y) (q : Form s Y) : Oriented q := by
  have he : π^2 * size⁻¹ = 1/8 := by
    unfold size
    field_simp
  obtain ⟨L,hd,ha⟩ := q.oriented_grassmann m (family hs) hs rfl
  rw [he] at hd
  exact ⟨L,hd,ha⟩

theorem exists_oriented (hs : 0 < s) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (odd s) Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)) (q : Form s Y),
      Symmetric (odd s) Y ∧ SimplyConnectedSpace Y ∧ Irreducible Y ∧ Covers q ∧ Oriented q := by
  obtain ⟨Y,d,e,f,q,m,c,h⟩ := double_cover hs
  exact ⟨Y,d,e,f,q,m,c,q.irreducible m (connected hs),h,orientation hs m q⟩

end Flat

end
end PolarHeat.ThreePlane
