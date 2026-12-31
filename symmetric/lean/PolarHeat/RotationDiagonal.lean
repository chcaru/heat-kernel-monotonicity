/-
The square root of two gives the isometric normalization of the toral inclusion.
-/
import PolarHeat.RotationBlocks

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

lemma diagonal_dot (k : ℕ) (x y : W n) : ⟪diagonal k x,diagonal k y⟫ = ⟪x,y⟫ := by
  have smul_dot := show ∀ (a b : ℝ) (u v : Alg (Row n k)), ⟪a • u,b • v⟫ = a * (b * ⟪u,v⟫) from
      fun a b u v => (real_inner_smul_left u (b • v) a).trans (congrArg (a * ·) (real_inner_smul_right u v b))
  rw [diagonal,diagonal,sum_inner,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,sum_eq_single i]
  · rw [smul_dot,axis_dot, if_pos rfl,RCLike.inner_apply,conj_trivial]
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · intro j _ hj
    rw [smul_dot,axis_dot, if_neg (Ne.symm hj),mul_zero,mul_zero]
  simp

def toral (n k : ℕ) : W n →ₗᵢ[ℝ] Alg (Row n k) :=
  LinearMap.isometryOfInner
    { toFun := diagonal k
      map_add' := by intros; simp [diagonal,add_div,add_smul,sum_add_distrib]
      map_smul' := by intros; simp [diagonal,Finset.smul_sum,smul_smul,mul_div_assoc] }
    (diagonal_dot k)

lemma toral_commute (k : ℕ) (x y : W n) : Commute (toral n k x).val (toral n k y).val := by
  change Commute (diagonal k x).val (diagonal k y).val
  simp only [diagonal,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact ((axis_commute k i j).smul_left _).smul_right _

end
end PolarHeat.RotationGroup
