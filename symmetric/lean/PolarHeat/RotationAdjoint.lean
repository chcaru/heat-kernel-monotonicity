/-
Conjugation by real rotations and the identity between its exponential and the adjoint flow.
-/
import PolarHeat.CommutatorProjection

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

def conjAct (x : SO ι) (A : Mat ι) : Mat ι := x.val * A * (x⁻¹).val

lemma conjAct_mul (x y : SO ι) (A : Mat ι) :
    conjAct (x*y) A = conjAct x (conjAct y A) := by
  simp only [conjAct,_root_.mul_inv_rev]
  change (x.val * y.val) * A * ((y⁻¹).val * (x⁻¹).val) = _
  simp only [Matrix.mul_assoc]

@[simp] lemma conjAct_one (A : Mat ι) : conjAct 1 A = A := by
  rw [conjAct,inv_one]
  change (1 : Mat ι) * A * 1 = A
  simp

lemma conjAct_exp (u : Alg ι) (B : Mat ι) :
    conjAct (expo u) B = exp (commutator (Mat ι) u.val) B := by
  rw [conjAct,inv_val,exp_val,exp_transpose,skew_transpose]
  exact (exp_commutator _ _).symm

def Preserves (S : Submodule ℝ (Mat ι)) (x : SO ι) :=
  ∀ A, S.starProjection (conjAct x A) = conjAct x (S.starProjection A)

lemma preserves_exp (S : Submodule ℝ (Mat ι)) (u : Alg ι) :
    Preserves S (expo u) ↔ Commute S.starProjection (exp (commutator (Mat ι) u.val)) := by
  unfold Preserves
  simp only [conjAct_exp]
  refine ⟨fun h => ?_,fun h A => DFunLike.congr_fun h.eq A⟩
  change _ * _ = _ * _
  exact ContinuousLinearMap.ext h

end
end PolarHeat.RotationGroup
