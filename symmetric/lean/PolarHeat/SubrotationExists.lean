/-
The induced metric and subgroup atlas have a common realization.
-/
import PolarHeat.SubrotationModel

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
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K}
theorem exists_model (r : Realizes S K) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace S Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,S) y)) (a : Y ≃ K),
      Model r a := by
  obtain ⟨d⟩ := patch_exists r
  haveI := r.connected
  letI := d.atlas
  letI := d.regular
  letI := (Riemann.ChordAtlas.speeds d.normalized).tensor
  exact ⟨K,Riemann.ChordAtlas.intrinsic d.normalized,d.atlas,
    (Riemann.ChordAtlas.speeds d.normalized).tensor,Equiv.refl _,d.induced⟩

end Subrotation

end
end PolarHeat.RotationGroup
