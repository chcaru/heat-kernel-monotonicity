/-
Right distances, adjacent gaps and the excess of the reflected gaps.
-/
import FirstFoot.LayerDrop

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace Layers

open BlockCost

def right (n : ℕ) (X : ℤ → ℝ) (x : ℝ) (i : ℕ) := X (mirror n i)-x

def excess (n : ℕ) (X : ℤ → ℝ) (i : ℕ) :=
  skewGap (i+1) (mirror n i) X

def z (n : ℕ) (X : ℤ → ℝ) (k : ℕ) := exp (-spacing X (mirror n k))

def nu (n k : ℕ) := multiplicity (k+1) (mirror n k)

variable {n h i k : ℕ} {T x : ℝ} {X : ℤ → ℝ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)
include hh

theorem inner (hk : k < h) : InnerBlock n (k+1) (mirror n k) := by
  unfold mirror
  constructor <;> omega

theorem nu_eq (hk : k < h) : nu n k = factor n h (h-k) := by
  unfold nu multiplicity factor mirror
  split_ifs <;> first | rfl | omega

theorem step (hk : k < h) (X : ℤ → ℝ) (x : ℝ) :
    right n X x k-right n X x (k+1) = spacing X (mirror n k) := by
  have he : (↑(mirror n k):ℤ)-1 = ↑(mirror n (k+1)) := by
    have := next_mirror hk hh; omega
  unfold right spacing
  rw [he]
  ring

theorem sum_excess (hi : i ≤ h) (hx : x ≤ X h) (hr : StrictMono X) :
    x-X i-right n X x i ≤ ∑ k ∈ Ico i h, excess n X k := by
  let f := fun k : ℕ => X k+right n X x k
  have he (k) (hk : k ∈ Ico i h) : excess n X k = f (k+1)-f k := by
    have h₁ := step hh (mem_Ico.mp hk).2 X x
    unfold excess skewGap
    rw [← h₁,spacing,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    dsimp only [f]
    push_cast
    ring
  rw [sum_congr rfl he,sum_Ico_sub _ hi]
  have h₀ := hr.monotone (show (h:ℤ) ≤ ↑(mirror n h) by unfold mirror; omega)
  dsimp only [f,right]
  linarith only [hx,h₀]

theorem row_range (hr : OrderedLift n T X) (hx : x ≤ X h) (hi : i ≤ k) (hk : k < h) :
    0 ≤ right n X x (k+1) ∧ right n X x (k+1) < right n X x k ∧
    right n X x k ≤ right n X x i := by
  unfold right mirror
  exact ⟨sub_nonneg.mpr (hx.trans (hr.strict.monotone (by omega))),
    sub_lt_sub_right (hr.strict (by omega)) _,
    sub_le_sub (hr.strict.monotone (by omega)) le_rfl⟩

end Layers

end
end HeatKernel.FirstFoot
