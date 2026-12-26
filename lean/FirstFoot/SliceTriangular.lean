/-
Finite differences isolate the leading coefficient in each derivative row.
-/
import FirstFoot.SliceTable

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {d j a b r : ℕ}

theorem null_ladder {c : ℝ} {f : ℕ → ℝ} (h : ∀ i, a ≤ i → f i = 0) :
    ladder c f b a = 0 := by
  induction b generalizing a with
  | zero => exact h _ le_rfl
  | succ b ih =>
    rw [ladder,ih (a := a+1) (fun i hi => h i (by omega)),ih h,mul_zero,add_zero]

theorem fall_zero (c : ℝ) (r a b : ℕ) (hr : r < b) :
    ladder (-1) (fun i => c*fall i r) b a = 0 := by
  induction r generalizing c a b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [ladder_input]
      apply null_ladder
      intro i _
      simp [fall]
  | succ r ih =>
    cases b with
    | zero => omega
    | succ b =>
      have he (i : ℕ) : c*fall (i+1) (r+1) + -1*(c*fall i (r+1)) =
          (c*(r+1:ℕ))*fall i r := by
        rw [fall_next,Nat.add_sub_cancel]
        ring
      rw [ladder_input]
      simp_rw [he]
      exact ih _ _ _ (by omega)

theorem fall_diag (c : ℝ) (r a : ℕ) :
    ladder (-1) (fun i => c*fall i r) r a = c*r.factorial := by
  induction r generalizing c a with
  | zero => simp [ladder,fall]
  | succ r ih =>
    have he (i : ℕ) : c*fall (i+1) (r+1) + -1*(c*fall i (r+1)) =
        (c*(r+1:ℕ))*fall i r := by
      rw [fall_next,Nat.add_sub_cancel]
      ring
    rw [ladder_input]
    simp_rw [he]
    rw [ih,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

end SliceLimit

end
end HeatKernel.FirstFoot
