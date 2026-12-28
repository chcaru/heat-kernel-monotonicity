/-
The contributions of unit lifts along the edge.
-/
import ClassicalGroups.TwoColumns

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

theorem aligned (j : Fin (m+1)) (h : j ≠ 0) : index m j = consecutive (m+1) j := by
  cases j using Fin.cases
  · contradiction
  simp [index,index_rev]

theorem fixed_column (v : Slice m) (T : ℝ) (s : ℂ) (i j : Fin (m+1))
    (hj : j ≠ 0) (hv : v.val j = 0) :
    splitJet v.val T s i j = (1:Matrix (Fin (m+1)) (Fin (m+1)) ℂ) i j := by
  simp only [splitJet,Matrix.of_apply,hj,if_false,hv,Int.cast_zero,aligned _ hj]
  exact zero_jet i j T

theorem unit_value (T : ℝ) (s : ℂ) (i : Fin (m+1)) :
    weight T (unitLift i) s = (splitJet (unitLift i).val T s).det := by
  simp [weight,priced]

theorem zero_value (m : ℕ) (T : ℝ) (s : ℂ) :
    weight T (unitLift (0:Fin (m+1))) s = (1+s)^m*Complex.exp (-2*T*s) := by
  rw [unit_value,det_one_col _ 0]
  · simp [splitJet,unitLift,Winding.single,index_rev]
  exact fun i j h => fixed_column (unitLift 0) T s i j h (by simp [unitLift,Winding.single,h])

def part (m : ℕ) (T : ℝ) (s : ℂ) (q : ℕ) :=
  s^m*B q q 1 (T:ℂ) - s^q*B q m 1 (T:ℂ)

theorem other_value (i : Fin m) (T : ℝ) (s : ℂ) :
    weight T (unitLift i.succ) s = part m T s i.rev.val := by
  rw [unit_value,two_columns _ 0 i.succ i.succ_ne_zero.symm]
  · simp [splitJet,part,unitLift,Winding.single,index,index_rev,i.succ_ne_zero.symm]
  exact fun a j h hj => fixed_column (unitLift i.succ) T s a j h
    (by simp [unitLift,Winding.single,hj])

theorem split_primary (m : ℕ) (T : ℝ) (s : ℂ) :
    primary m T s = (1+s)^m*Complex.exp (-2*T*s)+∑ q ∈ range m, part m T s q := by
  rw [primary,Fin.sum_univ_succ,zero_value,← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp Fin.revPerm (fun i : Fin m => part m T s i.val)]
  simp only [other_value,Fin.revPerm_apply]
end
end HeatKernel.FirstFoot.Cold
