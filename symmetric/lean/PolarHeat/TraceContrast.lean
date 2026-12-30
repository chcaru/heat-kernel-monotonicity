/-
Conjugating the off-diagonal basis vector gives the difference of two diagonal units.
-/
import PolarHeat.GrassmannMix

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

def contrast (i j : Nine) : G := Matrix.single i i 1 - Matrix.single j j 1

theorem mix_off (e : i ≠ j) : turn (mix i j) (off i j) = contrast i j := by
  ext a b
  unfold turn mix
  rw [rotate_columns]
  simp only [rotated,off,contrast,Matrix.add_apply,Matrix.sub_apply,Matrix.single_apply]
  have ht : ∀ x : Nine, x = i ∨ x = j ∨ (x ≠ i ∧ x ≠ j) := fun _ => by tauto
  have hs : halfRoot * halfRoot = 1/2 := half_square
  rcases ht a with rfl | rfl | ⟨hai,haj⟩ <;>
    rcases ht b with rfl | rfl | ⟨hbi,hbj⟩ <;>
    simp_all <;> first | ring1 | nlinarith | grind

theorem Closed.contrast (h : Closed M) (hoff : ∀ a b, a ≠ b → off a b ∈ M)
    (i j : Nine) : Grassmann.contrast i j ∈ M := by
  by_cases e : i = j
  · simp [e,Grassmann.contrast]
  rw [← mix_off e]
  exact h.orthogonal (mixes e) (hoff _ _ e)

end
end PolarHeat.Grassmann
