/-
All rotation matrices lie in one component. The induced model exists with the literal matrix carrier.
-/
import PolarHeat.RotationModel
import PolarHeat.RotationWords

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

theorem rotations_connected (h : 1 < Fintype.card ι) : ConnectedSpace (SO ι) := by
  have e (x : SO ι) : _root_.Joined 1 x := by
    obtain ⟨R,hR⟩ := realized x
    obtain ⟨l,rfl⟩ := has_word R
    have g := (mem_specialOrthogonalGroup_iff.mp x.property).2
    rw [← hR] at g
    obtain ⟨y,hy,hp⟩ := joins_word h l g
    rwa [← show y = x from Subtype.ext (hy.trans hR)]
  haveI : PathConnectedSpace (SO ι) :=
    ⟨⟨1⟩,fun x y => (e x).symm.trans (e y)⟩
  infer_instance

theorem exists_model (h : 1 < Fintype.card ι) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (Alg ι) Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,Alg ι) y)) (a : Y ≃ SO ι),
      Model a := by
  obtain ⟨d⟩ := patch_exists ι
  haveI := rotations_connected h
  letI := d.atlas
  letI := d.regular
  letI := (Riemann.ChordAtlas.speeds d.normalized).tensor
  exact ⟨SO ι,Riemann.ChordAtlas.intrinsic d.normalized,d.atlas,
    (Riemann.ChordAtlas.speeds d.normalized).tensor,Equiv.refl _,d.induced⟩

end
end PolarHeat.RotationGroup
