/-
Left and right translations preserve intrinsic distances.
-/
import PolarHeat.SubrotationSymmetric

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

namespace Model
variable (m : Model r a)
include m

lemma left_short (g : K) (x y : X) :
    dist (a.symm (g * a x)) (a.symm (g * a y)) ≤ dist x y := by
  haveI := m.distance
  let f := fun z => a.symm (g * a z)
  have h (z) : read a (f z) = left g.val (read a z) := by unfold f;rw [read_inv];rfl
  exact (m.toInduced.preserves (m.motion _ h) h (mul_left_norm g.val)).short x y

lemma right_short (g : K) (x y : X) :
    dist (a.symm (a x * g)) (a.symm (a y * g)) ≤ dist x y := by
  haveI := m.distance
  let f := fun z => a.symm (a z * g)
  have h (z) : read a (f z) = right g.val (read a z) := by unfold f;rw [read_inv];rfl
  exact (m.toInduced.preserves (m.motion _ h) h (mul_right_norm g.val)).short x y

lemma left_dist (g : K) (x y : X) :
    dist (a.symm (g * a x)) (a.symm (g * a y)) = dist x y := by
  apply le_antisymm (m.left_short g x y)
  simpa using m.left_short g⁻¹ (a.symm (g * a x)) (a.symm (g * a y))

lemma right_dist (g : K) (x y : X) :
    dist (a.symm (a x * g)) (a.symm (a y * g)) = dist x y := by
  apply le_antisymm (m.right_short g x y)
  simpa using m.right_short g⁻¹ (a.symm (a x * g)) (a.symm (a y * g))

end Model

end Subrotation

end
end PolarHeat.RotationGroup
