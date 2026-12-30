/-
An explicit two-coordinate rotation and its action on rows.
-/
import Mathlib.Tactic.Linarith
import PolarHeat.TracePermutation

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

def rotate (i j : Nine) (c s : ℝ) : G := of fun a b =>
  if a = i then (if b = i then c else 0) + (if b = j then s else 0)
  else if a = j then (if b = j then c else 0) - (if b = i then s else 0)
  else if a = b then 1 else 0

theorem rotated (i j : Nine) (c s : ℝ) (A : G) (a b : Nine) :
    (rotate i j c s * A) a b =
      if a = i then c*A i b + s*A j b
      else if a = j then c*A j b - s*A i b else A a b := by
  rw [Matrix.mul_apply]
  by_cases e : a = i
  · simp [rotate,e,add_mul,Finset.sum_add_distrib]
  by_cases e' : a = j
  · subst a; simp [rotate,e,sub_mul,Finset.sum_sub_distrib]
  simp [rotate,e,e']

theorem rotation (e : i ≠ j) {c s : ℝ} (hc : c^2+s^2 = 1) :
    rotate i j c s ∈ orthogonalGroup Nine ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext a b
  rw [rotated]
  simp only [transpose_apply, rotate,of_apply,one_apply]
  have ht : ∀ x : Nine, x = i ∨ x = j ∨ (x ≠ i ∧ x ≠ j) := fun _ => by tauto
  rcases ht a with rfl | rfl | ⟨hai,haj⟩ <;>
    rcases ht b with rfl | rfl | ⟨hbi,hbj⟩ <;>
    simp_all <;> first | ring1 | nlinarith | grind

end
end PolarHeat.Grassmann
