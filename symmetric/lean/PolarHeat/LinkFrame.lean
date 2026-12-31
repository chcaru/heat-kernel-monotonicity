/-
Each sum or difference plane has two nonzero orthogonal generators.
-/
import PolarHeat.RotationFolds

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

lemma seam_dot {i j : Fin (n+1)} (h : i ≠ j) (k : ℕ) (a b c d : Bool) :
    ⟪seam k i j a b,seam k i j c d⟫ = if a = c ∧ b = d then 2 else 0 := by
  rw [seam,seam,blade_pair]
  simp [h,eq_comm, mul_ite]

set_option maxHeartbeats 600000 in
lemma link_frame (k : ℕ) (h : i ≠ j) (s : Bool) : Frame (link k i j s) := by
  have z (a b : Bool) :
      ⟪link k i j s a,link k i j s b⟫ = if a = b then 4 else 0 := by
    cases s <;> cases a <;> cases b <;>
      simp only [link,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,
        if_false,if_true,inner_add_left,inner_neg_left,inner_add_right,inner_neg_right,
        seam_dot h] <;> norm_num
  constructor
  · intro b
    rw [← real_inner_self_eq_norm_sq,z,if_pos rfl]
    norm_num
  intro a b e
  rw [z,if_neg e]

end
end PolarHeat.RotationGroup
