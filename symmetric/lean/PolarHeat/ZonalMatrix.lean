/-
The diagonal Gram matrix is characterized by commutation with multiplication by cosine.
-/
import PolarHeat.ZonalShiftWeights

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

def diagonal (s : ℝ) (i j : ℕ) := if i = j then massSq s i else 0

def Commutes (s : ℝ) (B : ℕ → ℕ → ℝ) :=
  ∀ i j, up s i * B (i+1) j + down s i * B (i-1) j =
    up s j * B i (j+1) + down s j * B i (j-1)

theorem diagonal_commutes (hs : 0 < s) : Commutes s (diagonal s) := by
  intro i j
  by_cases a : i + 1 = j
  · subst j
    simp only [diagonal,if_neg (show i-1 ≠ i+1 by omega),
      if_neg (show i ≠ i+1+1 by omega),Nat.add_sub_cancel,mul_zero,zero_add,add_zero]
    exact balance hs i
  by_cases b : i = j + 1
  · subst i
    simp only [diagonal,if_neg a,if_neg (show j+1 ≠ j-1 by omega),
      Nat.add_sub_cancel,mul_zero,zero_add,add_zero]
    exact (balance hs j).symm
  have h (i j : ℕ) (hn : i ≠ j+1) : down s i * diagonal s (i-1) j = 0 := by
    cases i with
    | zero => simp
    | succ i => simp [diagonal,show i ≠ j by omega]
  rw [h i j b,show down s j * diagonal s i (j-1) = 0 by
    cases j with
    | zero => simp
    | succ j => simp [diagonal,show i ≠ j by omega]]
  simp [diagonal,a,b]

end
end PolarHeat.ClassicalType.Spheres
