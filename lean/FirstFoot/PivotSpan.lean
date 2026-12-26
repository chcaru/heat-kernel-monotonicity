/-
The extreme coefficients of the two-endpoint differential operators.
-/
import FirstFoot.SliceProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j a b : ℕ} {t : ℝ}

theorem ladder_support (c : ℝ) (f : ℕ → ℝ) (h : ∀ r, a ≤ r → r ≤ a+b → f r = 0) :
    ladder c f b a = 0 := by
  induction b generalizing a with
  | zero => exact h _ le_rfl le_rfl
  | succ b ih =>
    rw [ladder,ih (a := a+1) (fun r l u => h r (by omega) (by omega)),
      ih (fun r l u => h r l (by omega)),mul_zero,add_zero]

theorem ladder_last (c : ℝ) (f : ℕ → ℝ) (h : ∀ r, a ≤ r → r < a+b → f r = 0) :
    ladder c f b a = f (a+b) := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    rw [ladder,ih (a := a+1) (fun r l u => h r (by omega) (by omega)),
      ladder_support c f (fun r l u => h r l (by omega)),mul_zero,add_zero,show a+1+b = a+b.succ by omega]

theorem ladder_first (c : ℝ) (f : ℕ → ℝ) (h : ∀ r, a < r → r ≤ a+b → f r = 0) :
    ladder c f b a = c^b * f a := by
  induction b generalizing a with
  | zero => simp [ladder]
  | succ b ih =>
    rw [ladder,ladder_support c f (a := a+1) (fun r l u => h r l (by omega)),
      ih (fun r l u => h r l (by omega)),pow_succ]
    ring

end SliceLimit

end
end HeatKernel.FirstFoot
