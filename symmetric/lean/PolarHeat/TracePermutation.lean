/-
Move a nonzero entry to an arbitrary pair by a signed permutation.
-/
import PolarHeat.TraceReflection

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

theorem two_match (e : i ≠ j) (f : a ≠ b) :
    ∃ σ : Equiv.Perm Nine, σ i = a ∧ σ j = b := by
  let p := Equiv.swap i a
  have hi : p i = a := Equiv.swap_apply_left _ _
  have hj : a ≠ p j := hi ▸ p.injective.ne e
  refine ⟨p.trans (Equiv.swap (p j) b), ?_,Equiv.swap_apply_left _ _⟩
  exact (congrArg (Equiv.swap (p j) b) hi).trans (Equiv.swap_apply_of_ne_of_ne hj f)

theorem perm_entry (σ : Equiv.Perm Nine) (A : G) (i j : Nine) :
    turn (perm σ) A i j = A (σ i) (σ j) := by
  simp [turn,perm,Matrix.mul_apply,one_apply]

theorem Closed.all_off (h : Closed M) (ha : A ∈ M)
    (f : a ≠ b) (hn : A a b ≠ 0) (e : i ≠ j) : off i j ∈ M := by
  obtain ⟨σ,h₁,h₂⟩ := two_match e f
  exact h.off_entry (h.orthogonal (permutation σ) ha) e
    (by rw [perm_entry,h₁,h₂]; exact hn)

end
end PolarHeat.Grassmann
