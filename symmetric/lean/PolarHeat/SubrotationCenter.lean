/-
A group central element commutes with all its infinitesimal generators.
-/
import PolarHeat.SubrotationGeneration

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

theorem Realizes.central (r : Realizes S K) (z : K) (h : z ∈ Subgroup.center K) :
    ∀ A ∈ S, Commute z.val.val A := by
  intro A ha
  have he : (fun t : ℝ => z.val.val * flow A t) = (fun t => flow A t * z.val.val) := by
    funext t
    let v : S := ⟨t • A,S.smul_mem _ ha⟩
    exact congrArg (fun x : K => x.val.val)
      ((Subgroup.mem_center_iff.mp h (Subrotation.expo r v)).symm)
  have hu : HasDerivAt (flow A) A 0 := MatrixFlow.init A
  have hl := hu.const_mul z.val.val
  rw [he] at hl
  exact hl.unique (hu.mul_const z.val.val)

end
end PolarHeat.RotationGroup
