/-
The two planes in a pair of adjacent or nonadjacent blocks carry the difference and sum frequencies.
-/
import PolarHeat.CrossRotations
import PolarHeat.RotationPeriods
import PolarHeat.RotationModes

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

def link (k : ℕ) (i j : Fin (n+1)) (s t : Bool) : Alg (Row n k) :=
  seam k i j t false + if s = t then seam k i j (!t) true else -seam k i j (!t) true

def direction (i j : Fin (n+1)) (s : Bool) : W n :=
  dualStep n i + if s then dualStep n j else -dualStep n j

lemma link_mode (k : ℕ) (i j : Fin (n+1)) (s t : Bool) :
    Mode (toral n k) (direction i j s) (link k i j s t) := by
  have z : ∀ x : W n, ⁅(toral n k x).val,(link k i j s true).val⁆ =
      (2 * Real.pi * ⟪direction i j s,x⟫) • (link k i j s false).val := by
    intro x
    cases s <;> simp only [link,direction,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      Bool.true_eq_false,if_false,if_true,Submodule.coe_add,Submodule.coe_neg,
      Bracket.add_right,Bracket.neg_right,turn_seam,inner_add_left,inner_neg_left,
      mul_add,mul_neg,angle_eq,neg_smul,smul_neg,add_smul,smul_add] <;> abel
  have w : ∀ x : W n, ⁅(toral n k x).val,(link k i j s false).val⁆ =
      - ((2 * Real.pi * ⟪direction i j s,x⟫) • (link k i j s true).val) := by
    intro x
    cases s <;> simp only [link,direction,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      Bool.true_eq_false,if_false,if_true,Submodule.coe_add,Submodule.coe_neg,
      Bracket.add_right,Bracket.neg_right,turn_seam,inner_add_left,inner_neg_left,
      mul_add,mul_neg,angle_eq,neg_smul,smul_neg,add_smul,smul_add] <;> abel
  cases t
  · exact (plane_modes z w).2
  exact (plane_modes z w).1

end
end PolarHeat.RotationGroup
