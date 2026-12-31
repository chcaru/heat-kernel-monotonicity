/-
Riemannian realization of SO with the metric induced by its inclusion in the real matrices. No assumptions about geodesics or roots.
-/
import PolarHeat.RotationImmersion
import PolarHeat.EmbeddedRaySpeed

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace (Alg ι) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)]
    {a : X ≃ SO ι}

abbrev read (a : X ≃ SO ι) (x : X) : Mat ι := (a x).val

structure Model (a : X ≃ SO ι) : Prop extends Induced (Alg ι) (read a) where
  compact : CompactSpace X
  connected : ConnectedSpace X
  manifold : IsManifold 𝓘(ℝ,Alg ι) ∞ X
  distance : IsRiemannianManifold 𝓘(ℝ,Alg ι) X
  tensor : letI := manifold
    IsContMDiffRiemannianBundle 𝓘(ℝ,Alg ι) ∞ (Alg ι) (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)
  continuous : letI := manifold
    IsContinuousRiemannianBundle (Alg ι) (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)
  inverse : ∀ x, ∃ g : Mat ι → X,
    ContMDiffAt 𝓘(ℝ,Mat ι) 𝓘(ℝ,Alg ι) ∞ g (read a x) ∧
      ∀ᶠ y in 𝓝 x, g (read a y) = y

namespace PatchData
variable (d : PatchData ι) [ConnectedSpace (SO ι)]

set_option maxHeartbeats 600000 in
theorem induced :
    letI := d.atlas
    letI := d.regular
    letI := (speeds d.normalized).tensor
    letI := intrinsic d.normalized
    Model (Equiv.refl (SO ι)) := by
  letI := d.atlas
  letI := d.regular
  letI := (speeds d.normalized).tensor
  have h := agrees d.normalized
  have hm := (speeds d.normalized).smooth_tensor
  have hc := (speeds d.normalized).continuous_tensor
  have hi := d.local_inverse
  letI := intrinsic d.normalized
  exact ⟨h.2,rotations_compact,inferInstance,d.regular,h.1,hm,hc,hi⟩

end PatchData

end
end PolarHeat.RotationGroup
