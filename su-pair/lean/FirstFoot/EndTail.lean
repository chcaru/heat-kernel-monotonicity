/-
One period bounds the total occupation of a tail well beyond the tilt.
-/
import FirstFoot.EndSlope

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

def margin (n : ℕ) : ℝ := 4*n+4
def prob (x : ℝ) := 1/(1+exp x)

theorem complement (x : ℝ) : prob (-x) = 1-prob x := by
  rw [prob,prob,exp_neg]
  field_simp
  ring

theorem prob_anti : Antitone prob := fun _ _ h =>
  one_div_le_one_div_of_le (by positivity : 0 < 1+exp _) (add_le_add_right (exp_le_exp.mpr h) _)

theorem range_pos (x : ℝ) : 0 < prob x := by unfold prob; positivity

theorem range_le (x : ℝ) : prob x ≤ 1 := by linarith [range_pos (-x),complement x]

variable {n : ℕ} {u d : ℝ}

theorem small_tail (hu : margin n ≤ u) (hd : margin n ≤ d) :
    (2*n+1)*prob u ≤ prob (u-d)-prob u := by
  have hc : 2*((2:ℝ)*n+2) ≤ exp u := by
    unfold margin at hu
    linarith [add_one_le_exp u]
  have he : 2*((2:ℝ)*n+2)*exp (u-d) ≤ exp u := by
    suffices h : 2*((2:ℝ)*n+2) ≤ exp d by
      have hh := mul_le_mul_of_nonneg_right h (exp_pos (u-d)).le
      rwa [← exp_add,show d+(u-d) = u by ring] at hh
    unfold margin at hd
    linarith [add_one_le_exp d]
  unfold prob
  rw [le_sub_iff_add_le,← add_one_mul]
  field_simp
  linarith only [hc,he]

def cutoff (j i : ℤ) : ℝ := (if i ≤ j then 1 else 0) - (if i ≤ 0 then 1 else 0)

theorem cutoff_sum (j : ℤ) : HasSum (cutoff j) (j:ℝ) := by
  induction j using Int.induction_on with
  | zero =>
    simp only [Int.cast_zero]
    exact hasSum_zero.congr_fun fun i => by simp [cutoff]
  | succ j ih =>
    rw [Int.cast_add,Int.cast_one]
    refine (ih.add (hasSum_ite_eq ((j:ℤ)+1) (1:ℝ))).congr_fun fun i => ?_
    simp only [cutoff]
    split_ifs <;> first | omega | norm_num
  | pred j ih =>
    rw [Int.cast_sub,Int.cast_one]
    refine (ih.sub (hasSum_ite_eq (-(j:ℤ)) (1:ℝ))).congr_fun fun i => ?_
    simp only [cutoff]
    split_ifs <;> first | omega | norm_num

end Terminal

end
end HeatKernel.FirstFoot
