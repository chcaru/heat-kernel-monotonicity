/-
Existence for the orbit of every such twist on a connected rotation group.
-/
import PolarHeat.TwistedModel

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
namespace Twist
variable {r : Twist S}

set_option maxHeartbeats 600000 in
theorem exists_model [ConnectedSpace (SO ι)] (r : Twist S) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace S Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,S) y)) (a : Y ≃ r.Space),
      Model r a := by
  obtain ⟨d⟩ := patch_exists r
  haveI := r.connected
  letI := d.atlas
  letI := d.regular
  letI := (Riemann.ChordAtlas.speeds d.normalized).tensor
  exact ⟨r.Space,Riemann.ChordAtlas.intrinsic d.normalized,d.atlas,
    (Riemann.ChordAtlas.speeds d.normalized).tensor,Equiv.refl _,d.induced⟩

end Twist

end
end PolarHeat.RotationGroup
