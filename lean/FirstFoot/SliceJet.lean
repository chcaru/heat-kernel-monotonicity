/-
A second family of derivative rows at lift one obeys the same three-term recurrence as the adjusted moments.
-/
import FirstFoot.SliceLadder

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

theorem fall_up (k r i : ℕ) (c : ℝ) :
    k*ladder c (fall (k-1)) r i = ladder c (fall k) r (i+1) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [ladder,ladder,mul_add,ih,mul_left_comm (k:ℝ) c,ih]

theorem fall_down (k r i : ℕ) (c : ℝ) :
    ladder c (fall (k+1)) r i = ladder c (fall k) r i +
      i*ladder c (fall k) r (i-1) + r*ladder c (fall k) (r-1) i := by
  induction r generalizing i with
  | zero => simpa only [ladder,Nat.cast_zero,zero_mul,add_zero] using fall_next k i
  | succ r ih =>
    rw [ladder,ih (i+1),ih i]
    cases i <;> cases r <;> simp only [Nat.cast_succ,Nat.cast_zero,Nat.add_sub_cancel,
      Nat.zero_sub,ladder] <;> ring

def jet (t : ℝ) (r k : ℕ) := ladder (-(2*t)) (fall k) r 0

theorem jet_step (t : ℝ) (r k : ℕ) :
    jet t (r+1) k = k*jet t r (k-1) - 2*t*jet t r (k+1) + 2*t*r*jet t (r-1) k := by
  simp only [jet]
  rw [fall_down k,fall_up,ladder,Nat.cast_zero]
  ring

theorem pivot_step (t : ℝ) (r k : ℕ) :
    pivot (r+1) k = k*pivot r (k-1) - 2*t*pivot r (k+1) + 2*t*r*pivot (r-1) k := by
  rw [forward,backward]
  ring

end SliceLimit

end
end HeatKernel.FirstFoot
