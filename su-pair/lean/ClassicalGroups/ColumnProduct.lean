/-
Multiply the certified column factors and check the rank and length.
-/
import ClassicalGroups.ColumnCheck

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

open Ensemble (RatPoint)
open Ensemble.RatPoint

variable {B U C : RatPoint} {i y : ℕ}
def checkAll (n : ℕ) (B U : RatPoint) : List ℕ → ℕ → ℕ → Bool
  | [], i, _ => decide (i = n)
  | y :: l, i, a => checkRatio n B U i a y && checkAll n B U l (i+1) (a*(n-i)/(i+1))

def remaining : List ℕ → RatPoint
  | [] => 1
  | y :: l => remaining l * (1-fixed y)

theorem checks {l : List ℕ} (h : checkAll n B U l i (n.choose i) = true) :
    i+l.length = n ∧
    (∀ j < l.length, q n B.value U.value (i+j) < 1) ∧
    0 ≤ (remaining l).value ∧
    (remaining l).value ≤ ∏ j ∈ range l.length, (1-q n B.value U.value (i+j)) := by
  induction l generalizing i with
  | nil =>
    simp only [checkAll,decide_eq_true_eq] at h
    rw [remaining,value_lit]
    simp [h]
  | cons y l ih =>
    rw [checkAll,Bool.and_eq_true,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)] at h
    obtain ⟨hl,hh,hp,he⟩ := ih h.2
    obtain ⟨ha,hb⟩ := checked (by omega) h.1
    rw [remaining,value_mul,value_sub,value_lit,Nat.cast_one,List.length_cons,prod_range_succ']
    refine ⟨by omega,?_,mul_nonneg hp (sub_nonneg.mpr hb.le),?_⟩
    · rintro (_|j) hj
      · simpa using ha.trans_lt hb
      rw [show i+j.succ = i+1+j by omega]
      exact hh _ (by omega)
    rw [Nat.add_zero]
    refine (mul_le_mul he (sub_le_sub_left ha 1) (sub_nonneg.mpr hb.le) (hp.trans he)).trans_eq ?_
    congr 1
    exact prod_congr rfl fun j _ => by rw [show i+1+j = i+(j+1) by omega]

theorem bound {l : List ℕ} (h : checkAll n B U l 0 1 = true) :
    (∀ i < n, q n B.value U.value i < 1) ∧
    0 ≤ (remaining l).value ∧ (remaining l).value ≤ volume n B.value U.value := by
  have hh := checks (i:=0) (l:=l) (B:=B) (U:=U) (n:=n) (by simpa using h)
  simp only [Nat.zero_add] at hh
  simpa only [hh.1,volume] using hh.2
end
end HeatKernel.FirstFoot.LateTime.Finite
