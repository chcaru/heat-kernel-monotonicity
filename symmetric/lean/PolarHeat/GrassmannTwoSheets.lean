/-
The simply connected form covers the unoriented model with exactly two sheets at every point.
-/
import PolarHeat.GrassmannCoroots
import PolarHeat.UniversalSheets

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

theorem two_sheets (hs : 0 < s)
    (q : Restricted (odd s) Y (factors s) (cube (axis s))) (m : Symmetric (odd s) Y)
    [MetricSpace Z] [SimplyConnectedSpace Z] {p : Z → Y} (c : LocalCover p) (y : Y) :
    Nonempty (Bool ≃ {z // p z = y}) := by
  obtain ⟨e⟩ := q.sheets m (sheets hs) c
  haveI := m.connected
  haveI := ChartedSpace.locallyPathConnectedSpace (odd s) Y
  haveI : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined (q.expo 0) y
  exact ⟨e.trans (Equiv.ofBijective _ (c.2.1.monodromy_bijective (.mk γ)))⟩

end Flat

end
end PolarHeat.ThreePlane
