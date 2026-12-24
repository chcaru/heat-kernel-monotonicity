/-
Signed coefficients of the logarithmic derivatives of the reciprocal factors.
-/
import FirstFoot.LaurentPowers
import FirstFoot.TwoTails
import FirstFoot.ArrayLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def side (i : ℤ) : ℝ := if i ≤ 0 then -1 else 1

def tail (X : ℤ → ℝ) (c : ℝ) (i : ℤ) :=
  if i ≤ 0 then -rev (powers (odds X c i)) else powers (odds X c i)

variable {n : ℕ} {T c : ℝ} {X : ℤ → ℝ}

theorem odds_lt (hr : OrderedLift n T X) (hi : Inside X c) (i : ℤ) :
    odds X c i ∈ Set.Ioo 0 1 := by
  refine ⟨odds_pos _ _ _,?_⟩
  rw [odds]
  split
  next h => exact exp_lt_one_iff.mpr (sub_neg.mpr ((hr.strict.monotone h).trans_lt hi.1))
  next h => exact exp_lt_one_iff.mpr (sub_neg.mpr (hi.2.trans_le (hr.strict.monotone (by omega))))

theorem tail_sum (hr : OrderedLift n T X) (hi : Inside X c) (i : ℤ) :
    Summable (tail X c i) := by
  have h := (powers_sum (odds_lt hr hi i)).summable
  rw [tail]
  split
  · exact (sum_rev h).neg
  exact h

theorem tail_cost (hr : OrderedLift n T X) (hi : Inside X c) (i : ℤ) :
    HasSum (fun k => |tail X c i k|) (odds X c i/(1-odds X c i)) := by
  have ha := odds_lt hr hi i
  have h := powers_sum ha
  rw [tail]
  split
  · refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun k => ?_
    simp [rev,abs_of_nonneg (powers_pos ha (-k))]
  exact h.congr_fun fun k => abs_of_nonneg (powers_pos ha k)

theorem tail_square (X : ℤ → ℝ) (c : ℝ) (i k : ℤ) :
    conv (tail X c i) (tail X c i) k = D (tail X c i) k - side i * tail X c i k := by
  unfold tail side
  split
  · rw [neg_conv,conv_neg,neg_neg,rev_conv,rev,powers_square,D,D]
    simp only [Pi.neg_apply,rev,Int.cast_neg]
    ring
  rw [powers_square,one_mul]

theorem all_cost (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    Summable fun i => odds X c i/(1-odds X c i) := by
  apply both_tails
  · refine (hr.forward ht hi).cost.congr fun j => ?_
    rw [size_geom,odds,if_neg (by omega)]
    rfl
  refine (hr.backward ht hi).cost.congr fun j => ?_
  simp [size_geom,odds,leftArg]

theorem all_sum (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    Summable fun z : ℤ × ℤ => tail X c z.1 z.2 := by
  apply summable_abs_iff.mp
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    ⟨fun i => (tail_cost hr hi i).summable, ?_⟩
  exact (all_cost hr ht hi).congr fun i => (tail_cost hr hi i).tsum_eq.symm
end Laurent

end
end HeatKernel.FirstFoot
