/-
An integrable distribution on the integers from its cumulative probabilities.
-/
import FirstFoot.TailsOne

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

namespace CDF

def diff (c : ℤ → ℝ) (k : ℤ) := c k-c (k-1)
def residual (c : ℤ → ℝ) (k : ℤ) := stepOne k-c k

variable {c : ℤ → ℝ}

theorem positive (hm : Monotone c) (k : ℤ) : 0 ≤ diff c k :=
  sub_nonneg.mpr (hm (by omega))

theorem identity (c : ℤ → ℝ) (k : ℤ) :
    diff c k = (if k = 1 then (1:ℝ) else 0) + residual c (k-1) - residual c k := by
  unfold diff residual stepOne
  split_ifs <;> first | omega | ring

theorem prob (hs : Summable (residual c)) : HasSum (diff c) 1 := by
  have hu := ((hasSum_ite_eq (1:ℤ) (1:ℝ)).add
    ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr hs.hasSum)).sub hs.hasSum
  rw [add_sub_cancel_right] at hu
  exact hu.congr_fun (identity c)

theorem down_sum (hs : Summable (residual c)) (i : ℤ) :
    HasSum (fun k => if k ≤ i then diff c k else 0) (c i) := by
  let f := fun j => if j ≤ i then residual c j else 0
  have hf : Summable f := by
    refine (hs.indicator (Set.Iic i)).congr fun j => ?_
    simp [Set.indicator,f]
  have hu := ((hasSum_ite_eq (1:ℤ) (stepOne i)).add
    ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr hf.hasSum)).sub hf.hasSum
  have hv := hu.sub (hasSum_ite_eq (i+1) (residual c i))
  rw [add_sub_cancel_right,show stepOne i-residual c i = c i from sub_sub_cancel _ _] at hv
  refine hv.congr_fun fun k => ?_
  simp only [Function.comp_apply,Equiv.subRight_apply,f,identity]
  by_cases he : k = i+1
  · subst k
    simp only [add_sub_cancel_right]
    unfold residual stepOne
    split_ifs <;> first | omega | ring
  unfold residual stepOne
  split_ifs <;> first | omega | ring

theorem up_sum (hs : Summable (residual c)) (i : ℤ) :
    HasSum (fun k => if i < k then diff c k else 0) (1-c i) := by
  refine ((prob hs).sub (down_sum hs i)).congr_fun fun k => ?_
  rcases lt_or_ge i k with h|h
  · simp [h,h.not_ge]
  simp [h,h.not_gt]

end CDF

end
end HeatKernel.FirstFoot
