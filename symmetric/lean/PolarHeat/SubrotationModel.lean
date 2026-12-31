/-
A connected compact subgroup has its own intrinsic Riemannian path metric.
-/
import PolarHeat.SubrotationImmersion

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

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ K}

abbrev read (a : X ≃ K) (x : X) : Mat ι := (a x).val.val

structure Model (r : Realizes S K) (a : X ≃ K) : Prop extends Induced S (read a) where
  compact : CompactSpace X
  connected : ConnectedSpace X
  manifold : IsManifold 𝓘(ℝ,S) ∞ X
  distance : IsRiemannianManifold 𝓘(ℝ,S) X
  tensor : letI := manifold
    IsContMDiffRiemannianBundle 𝓘(ℝ,S) ∞ S (fun x : X => TangentSpace 𝓘(ℝ,S) x)
  continuous : letI := manifold
    IsContinuousRiemannianBundle S (fun x : X => TangentSpace 𝓘(ℝ,S) x)
  inverse : ∀ x, ∃ g : Mat ι → X,
    ContMDiffAt 𝓘(ℝ,Mat ι) 𝓘(ℝ,S) ∞ g (read a x) ∧
      ∀ᶠ y in 𝓝 x, g (read a y) = y

namespace PatchData
variable (d : PatchData r)

theorem induced :
    letI := r.connected
    letI := d.atlas
    letI := d.regular
    letI := (speeds d.normalized).tensor
    letI := intrinsic d.normalized
    Model r (Equiv.refl K) := by
  letI := d.atlas
  letI := d.regular
  haveI := r.connected
  haveI := r.compact
  letI := (speeds d.normalized).tensor
  have h := agrees d.normalized
  have hm := (speeds d.normalized).smooth_tensor
  have hc := (speeds d.normalized).continuous_tensor
  have hi := d.local_inverse
  letI := intrinsic d.normalized
  exact ⟨h.2,r.compact,r.connected,d.regular,h.1,hm,hc,hi⟩

end PatchData

end Subrotation

end
end PolarHeat.RotationGroup
