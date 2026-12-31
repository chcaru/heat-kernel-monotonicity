/-
Elementary skew generators and their Frobenius pairings.
-/
import PolarHeat.FrobeniusRotation
import PolarHeat.ExponentialFlow

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

def blade (a b : ι) : Alg ι :=
  ⟨single a b 1 - single b a 1, by
    change (_ - _)ᵀ = -(_ - _)
    rw [transpose_sub, transpose_single, transpose_single, neg_sub]⟩

omit [Fintype ι] in
lemma blade_neg (a b : ι) : blade b a = -blade a b := by
  ext1
  simp [blade]

omit [Fintype ι] in
@[simp] lemma blade_self (a : ι) : blade a a = 0 := by
  ext1
  simp [blade]

lemma blade_inner (a b : ι) (v : Alg ι) : ⟪blade a b, v⟫ = 2 * v.val a b := by
  change ((single a b (1 : ℝ) - single b a 1) * v.valᵀ).trace = _
  rw [Matrix.sub_mul, trace_sub, trace_single_mul, trace_single_mul, one_smul, one_smul,
    transpose_apply, skew_transpose, neg_apply]
  ring

lemma blade_pair (a b c d : ι) : ⟪blade a b, blade c d⟫ =
    2 * ((if c = a ∧ d = b then (1 : ℝ) else 0) - if d = a ∧ c = b then 1 else 0) := by
  rw [blade_inner]
  simp [blade, single_apply]

end
end PolarHeat.RotationGroup
