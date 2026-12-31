/-
The one-parameter subgroups indexed by all skew matrices.
-/
import PolarHeat.RotationMotions

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma expo_add (v : Alg ι) (s t : ℝ) :
    expo ((s+t) • v) = expo (s • v) * expo (t • v) :=
  Subtype.ext (MatrixFlow.product v.val s t)

lemma expo_inv (v : Alg ι) (t : ℝ) : (expo (t • v))⁻¹ = expo ((-t) • v) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← expo_add,add_neg_cancel,zero_smul,exp_zero]

lemma expo_left (v : Alg ι) (s t : ℝ) :
    (expo (s • v))⁻¹ * expo (t • v) = expo ((t-s) • v) := by
  rw [expo_inv,← expo_add,sub_eq_add_neg,add_comm]

lemma expo_twice (v : Alg ι) (t : ℝ) :
    expo (t • v) * expo (t • v) = expo ((2*t) • v) := by rw [← expo_add,two_mul]

end
end PolarHeat.RotationGroup
