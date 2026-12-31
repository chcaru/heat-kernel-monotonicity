/-
Explicit action on the four two-vectors joining two rotating blocks.
-/
import PolarHeat.BladeAction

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

def seam (k : ℕ) (i j : Fin (n+1)) (a b : Bool) : Alg (Row n k) :=
  blade (.inl (i,a)) (.inl (j,b))

lemma turn_seam (k : ℕ) (x : W n) (i j : Fin (n+1)) (a b : Bool) :
    ⁅(toral n k x).val,(seam k i j a b).val⁆ =
      ((if a then angle x i else -angle x i) • (seam k i j (!a) b).val) +
      ((if b then angle x j else -angle x j) • (seam k i j a (!b)).val) := by
  have h (u v : Row n k) : (blade v u).val = -(blade u v).val := by rw [blade_neg]; rfl
  rw [seam,act_blade]
  cases a <;> cases b <;>
    simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
      if_false,if_true,seam,(block_columns x i _).1,(block_columns x i _).2,
      (block_columns x j _).1,(block_columns x j _).2,map_neg,map_smul,alt_unit,neg_smul] <;>
    rw [h (.inl (i,_)) (.inl (j,_)),smul_neg] <;> abel

end
end PolarHeat.RotationGroup
