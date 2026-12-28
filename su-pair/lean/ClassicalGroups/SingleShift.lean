/-
All Taylor coefficients from the lifts with energy one. The constant coefficient is a trace.
-/
import ClassicalGroups.RowMass

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def firstRow (m : ℕ) (T : ℝ) := (2*T)^m/m.factorial * P (m+1) m T

def principal (m : ℕ) (T : ℝ) (q : ℕ) :=
  if q = 0 then firstRow m T else (-1:ℝ)^q * row (m+q) m T

theorem next_row (m : ℕ) (ht : 0 < T) :
    firstRow (m+1) T = ell (m+1) T - firstRow m T := by
  rw [firstRow,firstRow,ell,row,recurrence (m+1) m,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  field_simp

theorem trace_signed (m : ℕ) (ht : 0 < T) :
    (-1:ℝ)^m * ∑ j ∈ range (m+1), B j j 1 T = firstRow m T := by
  induction m with
  | zero => simp [firstRow,B,constant]
  | succ m ih =>
    rw [sum_range_succ,reverse _ _ ht,next_row m ht,← ih,ell,pow_succ]
    have he : (-1:ℝ)^m * (-1)^m = 1 := by rw [← mul_pow];simp
    linear_combination row (m+1) (m+1) T * he

theorem edge_jet (v : Fin (m+1) → ℤ) (T : ℝ) : jet v m T = jets v T := by
  ext i j : 1
  cases j using Fin.cases with
  | zero => simp [jet,jets,consecutive]
  | succ j =>
    have he : consecutive (m+1) j.succ = consecutive m j := by unfold consecutive;simp;omega
    simp [jet,jets,index,he]

theorem first_trace (m : ℕ) (T : ℝ) :
    ∑ i : Fin (m+1), term T m (unitLift i) = ∑ j ∈ range (m+1), B j j 1 T := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  refine Eq.trans ?_ ((trace_one (m+1) T).trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    rw [term,piece,priced,mul_one,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul,
      edge_jet,ShortTime.det_real]
    simp [ShortTime.atom,priced]
  exact sum_congr rfl fun i _ => by simp [B]

theorem single_shift (m q : ℕ) (ht : 0 < T) :
    (-1:ℝ)^m * ∑ i : Fin (m+1), term T (q+m) (unitLift i) = principal m T q := by
  by_cases h : q = 0
  · rw [principal,if_pos h,h,zero_add,first_trace,trace_signed m ht]
  rw [principal,if_neg h,sum_eq_single_of_mem 0 (mem_univ 0)
    (fun i _ hi => other_zero (m:=m) (by omega : m < q+m) T hi),sharp_term,reverse _ _ ht,pow_add,add_comm q m]
  have he : (-1:ℝ)^m * (-1)^m = 1 := by rw [← mul_pow];simp
  linear_combination (-1:ℝ)^q * row (m+q) m T * he
end
end HeatKernel.FirstFoot.Layer
