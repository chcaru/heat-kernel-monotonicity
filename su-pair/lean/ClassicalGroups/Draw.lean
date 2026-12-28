/-
Column coordinates with their linear cost, charge, and diagram size.
-/
import ClassicalGroups.ColumnTelescoping

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


abbrev Counts (n : ℕ) := Fin n → ℕ

def draw (g : Counts n) : Shape n := ∑ k, g k • col k

def cost (k : Fin n) := (k.val:ℝ)*(n-k.val)
def charge (g : Counts n) := ∑ k, (g k:ℝ)*cost k
def boxes (g : Counts n) := ∑ k, g k*hgt k

theorem draw_at (g : Counts n) (i : Fin n) :
    draw g i = ∑ k, (g k:ℤ) * col k i := by
  simp only [draw,Finset.sum_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul]

theorem draw_add (f g : Counts n) : draw (f+g) = draw f + draw g := by
  simp only [draw,Pi.add_apply,add_nsmul,sum_add_distrib]

theorem charge_add (f g : Counts n) : charge (f+g) = charge f + charge g := by
  simp [charge,add_mul,sum_add_distrib]

theorem draw_mono (g : Counts n) : Monotone (draw g) := by
  intro i j hij
  rw [draw_at,draw_at]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (col_mono k hij) (by positivity)

theorem draw_sum (g : Counts n) :
    ∑ i, draw g i = ∑ k, (g k:ℤ)*(if lower k then -(hgt k:ℤ) else (hgt k:ℤ)) := by
  simp_rw [draw_at]
  rw [sum_comm]
  simp_rw [← mul_sum,col_mass]

theorem draw_boxes (g : Counts n) : |(↑(∑ i, draw g i):ℝ)| ≤ boxes g := by
  rw [draw_sum,boxes,Int.cast_sum,Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  split <;> simp [abs_mul]

theorem price (k : Fin n) :
    cost k = (hgt k:ℝ)*(n-hgt k) := by
  rw [cost,hgt,min_def]
  split
  · rfl
  rw [Nat.cast_sub k.isLt.le];ring

theorem half (k : Fin n) : (hgt k:ℝ)/2 * n ≤ cost k := by
  have he : 2*(hgt k:ℝ) ≤ n := by
    exact_mod_cast (show 2*hgt k ≤ n by unfold hgt;omega)
  rw [price]
  nlinarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ hgt k by positivity)]

theorem base_charge (g : Counts n) : (boxes g:ℝ)/2*n ≤ charge g := by
  rw [boxes,charge,Nat.cast_sum,sum_div,sum_mul]
  apply sum_le_sum
  intro k _
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left (half k) (by positivity : (0:ℝ) ≤ g k)]
end
end HeatKernel.FirstFoot.LateTime
