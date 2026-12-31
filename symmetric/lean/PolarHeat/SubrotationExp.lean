/-
Exponential and matrix inclusion of a connected compact rotation subgroup.
-/
import PolarHeat.InfinitesimalSubgroup
import PolarHeat.RotationAtlas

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

abbrev raw (x : K) : Mat ι := x.val.val

lemma raw_cont : Continuous (raw (K := K)) :=
  continuous_subtype_val.comp continuous_subtype_val

def expo (r : Realizes S K) (u : S) : K :=
  ⟨RotationGroup.expo ⟨u.val,r.skewed u.property⟩,r.member _ u.property⟩

@[simp] lemma expo_zero (r : Realizes S K) : expo r 0 = 1 := by
  apply Subtype.ext
  exact Subtype.ext (NormedSpace.exp_zero (𝔸 := Mat ι))

lemma expo_cont (r : Realizes S K) : Continuous (expo r) :=
  Continuous.subtype_mk (RotationGroup.expo_cont.comp
    (Continuous.subtype_mk continuous_subtype_val _)) _

end Subrotation

end
end PolarHeat.RotationGroup
