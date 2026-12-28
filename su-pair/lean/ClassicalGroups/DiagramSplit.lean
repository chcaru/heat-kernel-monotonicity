/-
Splitting the columns into two small diagrams and the remaining tall columns.
-/
import ClassicalGroups.DrawLabels

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def thin (u : ℝ) (k : Fin n) := u*hgt k ≤ n
instance (u : ℝ) (k : Fin n) : Decidable (thin u k) := Real.decidableLE _ _

def top (u : ℝ) (g : Counts n) : Counts n :=
  fun k => if thin u k ∧ ¬lower k then g k else 0
def bottom (u : ℝ) (g : Counts n) : Counts n :=
  fun k => if thin u k ∧ lower k then g k else 0
def tall (u : ℝ) (g : Counts n) : Counts n :=
  fun k => if thin u k then 0 else g k

theorem split (u : ℝ) (g : Counts n) : top u g + bottom u g + tall u g = g := by
  ext k
  by_cases h : thin u k <;> by_cases h' : lower k <;> simp [h,h',top,bottom,tall]

theorem top_nonneg (u : ℝ) (g : Counts n) (i : Fin n) : 0 ≤ draw (top u g) i := by
  rw [draw_at]
  refine sum_nonneg fun k _ => ?_
  by_cases h : lower k
  · simp [top,h]
  simp only [col,if_neg h,right]
  split <;> simp

theorem bottom_nonpos (u : ℝ) (g : Counts n) (i : Fin n) : draw (bottom u g) i ≤ 0 := by
  rw [draw_at]
  refine sum_nonpos fun k _ => ?_
  by_cases h : lower k
  · simp only [col,if_pos h,left]
    split <;> simp
  simp [bottom,h]

theorem top_sum (u : ℝ) (g : Counts n) : ∑ i, draw (top u g) i = boxes (top u g) := by
  rw [draw_sum,boxes,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : lower k <;> simp [top,h]

theorem bottom_sum (u : ℝ) (g : Counts n) :
    ∑ i, reflected (draw (bottom u g)) i = boxes (bottom u g) := by
  unfold reflected
  rw [sum_neg_distrib,show ∑ i : Fin n, draw (bottom u g) i.rev = ∑ i, draw (bottom u g) i
    from Equiv.sum_comp Fin.revPerm _,draw_sum,boxes,Nat.cast_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h : lower k <;> simp [bottom,h]

theorem shape_level {d : ℕ} {p : Shape n} (hp : Monotone p) (h0 : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = (d:ℤ)) : InLevel d (base n + p) := by
  refine ⟨fun i j h => add_lt_add_of_lt_of_le (show base n i < base n j from
    (by simp [base];omega)) (hp h.le),fun i => add_nonneg (by simp [base]) (h0 i),?_⟩
  simp only [Pi.add_apply,sum_add_distrib,base_total,hs]

def firstPart (u : ℝ) (g : Counts n) : Diagram n :=
  (boxes (top u g),base n + draw (top u g))
def secondPart (u : ℝ) (g : Counts n) : Diagram n :=
  (boxes (bottom u g),base n + reflected (draw (bottom u g)))

theorem top_weight (u x : ℝ) (g : Counts n) :
    activity x (firstPart u g) = x^boxes (top u g) * D (draw (top u g))^2 := by
  have h := shape_level (draw_mono _) (top_nonneg u g) (top_sum u g)
  simp [activity,firstPart,gate,h,D,sq_abs]

theorem bottom_weight (u x : ℝ) (g : Counts n) :
    activity x (secondPart u g) = x^boxes (bottom u g) * D (draw (bottom u g))^2 := by
  have h := shape_level (fun _ _ hij => neg_le_neg (draw_mono (bottom u g)
    (Fin.rev_le_rev.mpr hij))) (fun i => neg_nonneg.mpr (bottom_nonpos u g i.rev))
      (bottom_sum u g)
  change InLevel (boxes (bottom u g)) (base n + reflected (draw (bottom u g))) at h
  rw [← dual_D (draw (bottom u g))]
  simp [activity,secondPart,gate,h,D,sq_abs]
end
end HeatKernel.FirstFoot.LateTime
