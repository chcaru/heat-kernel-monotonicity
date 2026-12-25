/-
Lowering a positive spatial power duplicates a row, so only the raised powers contribute.
-/
import FirstFoot.RadialTranspose

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ}

theorem lower_vanish (p : Bank n) (i : Fin n) :
    (consecutive n i:ℝ) *
      det (Function.update (p ∘ consecutive n) i (p (consecutive n i - 1))) = 0 := by
  by_cases he : consecutive n i = 0
  · rw [he,Nat.cast_zero,zero_mul]
  unfold consecutive at he
  let j : Fin n := ⟨i.val+1,by omega⟩
  have hj : j ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    unfold j at hv
    simp at hv
  have hv : p (consecutive n i-1) = (p ∘ consecutive n) j := by
    simp only [Function.comp_apply,consecutive,j]
    congr 1
  rw [hv,repeated_row _ i j hj,mul_zero]

def columns (p : Rows n) : Bank n := fun k i => p i k
def rowsAt (p : Rows n) : Table n := fun i => p i ∘ consecutive n
def advance (p : Rows n) (t : ℝ) : Rows n := fun i => Gaussian.lowering t (p i)

theorem lower_entry (p : Rows n) (t : ℝ) (i : Fin n) :
    swap (rowsAt (advance p t)) i =
      (consecutive n i : ℝ) • columns p (consecutive n i-1) +
      (-(2*t)) • columns p (consecutive n i+1) := by
  funext j
  simp [swap,rowsAt,advance,Gaussian.lowering,act,columns]
  ring

theorem by_orders (p : Rows (n+1)) (t : ℝ) :
    change (rowsAt p) (rowsAt (advance p t)) = -(2*t)*sample (top n (n+1)) p := by
  rw [change_swap]
  have hs : swap (rowsAt p) = columns p ∘ consecutive (n+1) := rfl
  have he : sample (top n (n+1)) p = minor (columns p) (top n (n+1)) :=
    swap_det (columns p ∘ top n (n+1))
  rw [hs,he,← first_order,change,Wronskians.step,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [lower_entry,update_linear,lower_vanish,zero_add,Wronskians.shifted]

end Radial

end
end HeatKernel.FirstFoot
