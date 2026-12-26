/-
Weak ordering on a half-circle is equivalent to the adjacent-gap comparisons alone.
-/
import FirstFoot.ArcFold

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ArcRank

variable {n : ℕ} {X : ℤ → ℝ} {T : ℝ} {i j a l : ℤ}

def test (n : ℕ) (X : ℤ → ℝ) (a : ℤ) : Prop :=
  ∀ i j : ℤ, i < j → j < i+n → i+j+1=a → block X 1 j ≤ block X 1 i

theorem test_iff : test n X a ↔ Folded n X a := by
  have hs (u : ℤ) :
      block X 1 u ≤ block X 1 (a-u-1) ↔ pairCenter X a (u+1) ≤ pairCenter X a u := by
    unfold block pairCenter
    rw [sub_add_cancel,show a-(u+1)=a-u-1 by omega]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h i hi j hj hij
    have h₀ := mem_reps.mp hi
    have h₁ := mem_reps.mp hj
    clear hj
    revert h₁
    induction j, hij using Int.leInduction with
    | base => exact fun _ => le_rfl
    | succ j hij ih =>
      intro hj
      exact ((hs j).mp (h (a-j-1) j (by omega) (by omega) (by omega))).trans (ih (by omega))
  intro h i j hij hji he
  rw [show i = a-j-1 by omega,hs j]
  exact h (mem_reps.mpr (by omega)) (mem_reps.mpr (by omega)) (by omega)

end ArcRank

end
end HeatKernel.FirstFoot
