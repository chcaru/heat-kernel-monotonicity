/-
Compatible point reflections preserve pairs of opposite subgroup matrices.
-/
import PolarHeat.SubrotationGeodesic
import PolarHeat.RotationReflections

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

theorem Model.point_neg (m : Model r a) :
    ∃ R : Reflections S X,
      ∀ x y z, read a z = -read a y → read a (R.s x z) = -read a (R.s x y) := by
  haveI := m.compact
  haveI := m.manifold
  haveI := m.distance
  haveI := m.tensor
  obtain ⟨u,hu,hs,ho⟩ := Reflection.opposite_radius (E := S) (X := X)
  choose s h g using m.at_point
  let R : Reflections S X :=
    ⟨s,h,segments S,u,hu,hs,fun x => ⟨(s x).isometry,fun y => ho x y _ (h x)⟩⟩
  refine ⟨R,fun x y z e => ?_⟩
  change (a (s x z)).val.val = -(a (s x y)).val.val
  rw [g,g]
  change ((a x).val.val * ((a z).val⁻¹).val) * (a x).val.val =
    -(((a x).val.val * ((a y).val⁻¹).val) * (a x).val.val)
  rw [inv_val,inv_val,show (a z).val.val = -(a y).val.val from e,
    transpose_neg,Matrix.mul_neg,Matrix.neg_mul]

end Subrotation

end
end PolarHeat.RotationGroup
