/-
Addition and inversion on exponential curves.
-/
import PolarHeat.SubrotationExp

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

lemma expo_add (v : S) (s t : ℝ) :
    expo r ((s+t) • v) = expo r (s • v) * expo r (t • v) :=
  Subtype.ext (Subtype.ext (MatrixFlow.product v.val s t))

lemma expo_inv (v : S) (t : ℝ) : (expo r (t • v))⁻¹ = expo r ((-t) • v) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← expo_add,add_neg_cancel,zero_smul,expo_zero]

lemma expo_left (v : S) (s t : ℝ) :
    (expo r (s • v))⁻¹ * expo r (t • v) = expo r ((t-s) • v) := by
  rw [expo_inv,← expo_add,sub_eq_add_neg,add_comm]

lemma expo_twice (v : S) (t : ℝ) :
    expo r (t • v) * expo r (t • v) = expo r ((2*t) • v) := by rw [← expo_add,two_mul]

end Subrotation

end
end PolarHeat.RotationGroup
