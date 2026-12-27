/-
Finite differences on the derivative index, with a variable scalar added to the shift.
-/
import FirstFoot.SliceAtoms

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

def ladder (c : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | r+1, i => ladder c f r (i+1) + c*ladder c f r i

theorem ladder_input (c : ℝ) (f : ℕ → ℝ) (r i : ℕ) :
    ladder c f (r+1) i = ladder c (fun k => f (k+1)+c*f k) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [ladder,ih,ih,ladder]

theorem ladder_add (c a : ℝ) (f g : ℕ → ℝ) (r i : ℕ) :
    ladder c (fun k => f k + a*g k) r i = ladder c f r i + a*ladder c g r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [ladder,ih,ih,ladder,ladder]
    ring

theorem ladder_step (c : ℝ) (f : ℕ → ℝ) (a b : ℕ) :
    ladder c (fun r => ladder (-c) f r 0) b a = ladder (-c) f a b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    rw [ladder,ih,ih,ladder]
    ring

def fall (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | r+1 => (k:ℝ)*fall (k-1) r

theorem fall_next (k r : ℕ) :
    fall (k+1) r = fall k r + (r:ℝ)*fall k (r-1) := by
  induction r generalizing k with
  | zero => simp [fall]
  | succ r ih =>
    cases k with
    | zero =>
      cases r <;> simp [fall]
    | succ k =>
      simp only [fall,Nat.add_sub_cancel,Nat.cast_succ]
      have hh := ih k
      cases r with
      | zero => simp only [fall,Nat.cast_zero]; ring
      | succ r =>
        simp only [Nat.cast_succ,fall,Nat.add_sub_cancel] at hh ⊢
        linear_combination ((k:ℝ)+1) * hh

end SliceLimit

end
end HeatKernel.FirstFoot
