/-
Elementary skew generators span the entire tangent space.
-/
import PolarHeat.BladePairing

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma blade_span (S : Submodule ℝ (Alg ι)) (h : ∀ a b : ι, blade a b ∈ S) : S = ⊤ := by
  have q : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext1
    ext i j
    have e := (S.mem_orthogonal v).mp hv _ (h i j)
    rw [blade_inner] at e
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  rw [← S.orthogonal_orthogonal,q]
  simp

lemma blade_sq {a b : ι} (h : a ≠ b) : ‖blade a b‖ ^ 2 = 2 := by
  rw [←real_inner_self_eq_norm_sq,blade_pair]
  simp [h]

end
end PolarHeat.RotationGroup
