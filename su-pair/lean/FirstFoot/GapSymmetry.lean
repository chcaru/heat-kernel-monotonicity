/-
Reflection symmetry of terminal spacings is exactly the degeneracy of the corresponding center list.
-/
import FirstFoot.GapProfile
import FirstFoot.ProfileEqual

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ArcRank

variable {n : ℕ} {X : ℤ → ℝ} {T : ℝ} {i j a l : ℤ}

def symmetry (X : ℤ → ℝ) (a : ℤ) : Prop :=
  ∀ k, block X 1 k = block X 1 (a-k-1)

theorem symmetry_iff : symmetry X a ↔ ∀ i j, pairCenter X a i = pairCenter X a j := by
  have h (k : ℤ) :
      block X 1 k = block X 1 (a-k-1) ↔ pairCenter X a k = pairCenter X a (k+1) := by
    unfold block pairCenter
    rw [sub_add_cancel,show a-(k+1)=a-k-1 by omega]
    constructor <;> intro e <;> linarith only [e]
  constructor
  · intro hs i j
    have hu (k : ℤ) := (h k).mp (hs k)
    induction j using Int.inductionOn' (b := i) with
    | zero => rfl
    | succ k _ ih => exact ih.trans (hu k)
    | pred k _ ih =>
      have he := hu (k-1)
      rw [sub_add_cancel] at he
      exact ih.trans he.symm
  exact fun he k => (h k).mpr (he k _)

theorem equal_blocks (hs : symmetry X a) (he : i+j+l = a) :
    block X l i = block X l j := by
  have h := symmetry_iff.mp hs j (j+l)
  rw [pairCenter,pairCenter,show a-j=i+l by omega,show a-(j+l)=i by omega] at h
  unfold block
  linarith only [h]

end ArcRank

end
end HeatKernel.FirstFoot
