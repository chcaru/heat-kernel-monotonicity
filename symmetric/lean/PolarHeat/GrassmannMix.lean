/-
Conjugating through 45 degrees gives off-diagonal entries from diagonal differences.
-/
import Mathlib.Tactic.LinearCombination
import PolarHeat.GrassmannRotation
import Mathlib.Analysis.Real.Sqrt

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

def halfRoot : ℝ := √2 / 2

theorem half_square : halfRoot * halfRoot = 1/2 := by
  unfold halfRoot
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def mix (i j : Nine) := rotate i j halfRoot halfRoot

theorem mixes (e : i ≠ j) : mix i j ∈ orthogonalGroup Nine ℝ :=
  rotation e (by nlinarith [half_square])

theorem rotate_columns (i j : Nine) (c s : ℝ) (A : G) (a b : Nine) :
    (A * (rotate i j c s)ᵀ) a b =
      if b = i then c*A a i + s*A a j
      else if b = j then c*A a j - s*A a i else A a b := by
  rw [← Matrix.transpose_apply (A * (rotate i j c s)ᵀ) b a, Matrix.transpose_mul, Matrix.transpose_transpose,rotated]
  rfl

theorem mixed (ha : A.IsSymm) (e : i ≠ j) :
    turn (mix i j) A i j = (A j j - A i i) / 2 := by
  unfold turn mix
  rw [rotate_columns,if_neg e.symm,if_pos rfl,rotated,rotated,if_pos rfl,if_pos rfl,ha.apply i j]
  linear_combination (A j j - A i i)*half_square

end
end PolarHeat.Grassmann
