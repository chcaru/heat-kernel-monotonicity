/-
Deleting the i-th linear factor and conditioning on zero total.
-/
import FirstFoot.MarkedBit
import FirstFoot.TailsOne
import FirstFoot.ConditionalMeans

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

namespace OrderedLift

variable {Y : ℤ → ℝ} {m : ℕ} {T : ℝ} (hr : OrderedLift m T Y) (ht : 0 < T)
  (c : ℝ) (q : IntegerLaw)

/-- Remaining factors, including the external law, when one bit is removed. -/
def others (i : ℤ) : IntegerLaw :=
  q.plus ((active_bern (hr.right_sum ht c)).rest (active_bern (hr.left_sum ht c)).flip i)

/-- The unnormalized probability of a vacancy at site i and zero total.
A vacancy is a zero bit on the right and a negative step on the left. -/
def emptyMass : ℤ → ℝ :=
  joinTails
    (fun j => 1/(1+exp (rightArg Y c j)) * (hr.others ht c q (j+1)).mass 0)
    (fun j => exp (leftArg Y c j)/(1+exp (leftArg Y c j)) * (hr.others ht c q (-(j:ℤ))).mass 1)

def emptyAt (i : ℤ) := hr.emptyMass ht c q i / (hr.bits ht c).hit q

theorem empty_split (hr : OrderedLift m T Y) (ht : 0 < T) (c : ℝ) (q : IntegerLaw) (i : ℤ) :
    stepOne i * (hr.bits ht c).hit q - hr.emptyMass ht c q i =
      (active_bern (hr.right_sum ht c)).marked (active_bern (hr.left_sum ht c)).flip q i := by
  unfold bits emptyMass Active.marked
  rw [Active.hit_remove _ _ _ i]
  refine cases_label (fun k => stepOne k *
    (joinTails (fun j => bern (exp_pos (rightArg Y c j)))
      (fun j => (bern (exp_pos (leftArg Y c j))).flip) k).hit (hr.others ht c q k)
    - hr.emptyMass ht c q k =
    (joinTails (fun j => bern (exp_pos (rightArg Y c j)))
      (fun j => (bern (exp_pos (leftArg Y c j))).flip) k).restricted (hr.others ht c q k))
      (fun j => ?_) (fun j => ?_) i
  · rw [emptyMass,join_pos,join_pos,stepOne,if_pos (by omega),one_mul,bern_hit,bern_mark]
    ring
  rw [emptyMass,join_neg,join_neg,stepOne,if_neg (by omega),zero_mul,zero_sub,flip_mark]

theorem vacancy_sum (hr : OrderedLift m T Y) (ht : 0 < T) (c : ℝ) (q : IntegerLaw)
    (hh : 0 < (hr.bits ht c).hit q) :
    HasSum (fun j => stepOne j - hr.emptyAt ht c q j)
      (((hr.bits ht c).givenZero q hh).mean) := by
  rw [mean_given]
  refine (((active_bern (hr.right_sum ht c)).marked_sum
    (active_bern (hr.left_sum ht c)).flip q).div_const ((hr.bits ht c).hit q)).congr_fun
    fun i => ?_
  rw [← hr.empty_split ht c q i,emptyAt,sub_div,mul_div_cancel_right₀ _ hh.ne']

end OrderedLift

namespace Motion

variable {n m r : ℕ} {T : ℝ} (M : Motion n (slot+1)) (Y : Trajectory m) (Z : Trajectory r)

def emptyAt (ht : 0 < T) : ℤ → ℝ :=
  (Y.row T ht).emptyAt ht (M.first T) ((M.triple Y Z ht).V.plus (M.triple Y Z ht).R)

theorem vacancy_sum (ht : 0 < T) :
    HasSum (fun j => stepOne j - M.emptyAt Y Z ht j) ((M.triple Y Z ht).conditionalH.mean-1) := by
  rw [TripleLaw.conditionalH,mean_shift,Int.cast_one,add_sub_cancel_right]
  exact (Y.row T ht).vacancy_sum ht (M.first T) _ _

end Motion

end
end HeatKernel.FirstFoot
