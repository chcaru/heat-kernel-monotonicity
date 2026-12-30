/-
Uniqueness of the norm and orthogonality relations from the zeroth column.
-/
import PolarHeat.ZonalMatrix

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

theorem Commutes.unique {B C : ℕ → ℕ → ℝ} (hs : 0 < s)
    (hb : Commutes s B) (hc : Commutes s C) (h : ∀ i, B i 0 = C i 0) :
    B = C := by
  ext i j
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    cases j with
    | zero => exact h i
    | succ j =>
      have ha := hb i j
      rw [ih _ (by omega) (i+1),ih _ (by omega) (i-1),ih (j-1) (by omega) i,hc i j] at ha
      exact mul_left_cancel₀ (up_pos hs _).ne' (add_right_cancel ha.symm)

theorem Commutes.solve {B : ℕ → ℕ → ℝ} (hs : 0 < s) (hb : Commutes s B)
    (h : ∀ i, B i 0 = 0 ∨ i = 0) (i j : ℕ) :
    B i j = diagonal s i j * B 0 0 := by
  have he : B = fun a b => diagonal s a b * B 0 0 := by
    apply hb.unique hs
    · intro a b
      dsimp only
      rw [← mul_assoc,← mul_assoc,← add_mul,diagonal_commutes hs a b]
      ring
    intro a
    by_cases ha : a = 0
    · subst a
      simp [diagonal,massSq]
    simp [diagonal,ha,(h a).resolve_right ha]
  exact congrFun (congrFun he i) j

end
end PolarHeat.ClassicalType.Spheres
