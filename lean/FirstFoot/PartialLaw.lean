/-
A product of countably many integer laws. Summable first moments
control the amount moved away from zero. Divide each finite convolution
by the probability that no summand moves. The resulting entries increase.
-/
import FirstFoot.MomentSize
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


theorem positive_product {u : ℕ → ℝ} (hp : ∀ n, 0 < u n)
    (hs : Summable fun n => 1-u n) : ∃ r, 0 < r ∧
    Tendsto (fun n => ∏ i ∈ range n, u i) atTop (𝓝 r) := by
  have hl : Summable (fun i => log (u i)) := by
    refine (Real.summable_log_one_add_of_summable hs.neg).congr fun i => ?_
    rw [show 1 + -(1-u i) = u i by ring]
  exact ⟨_,exp_pos _,(Real.hasProd_of_hasSum_log hp hl.hasSum).tendsto_prod_nat⟩

namespace IntegerLaw

def partialLaw (f : ℕ → IntegerLaw) : ℕ → IntegerLaw
  | 0 => point
  | n+1 => (partialLaw f n).plus (f n)

def still (f : ℕ → IntegerLaw) (n : ℕ) := ∏ i ∈ range n, (f i).mass 0

structure Active (f : ℕ → IntegerLaw) : Prop where
  zero : ∀ i, 0 < (f i).mass 0
  cost : Summable fun i => (f i).size

namespace Active

variable {f : ℕ → IntegerLaw} (h : Active f)
include h

theorem still_pos (n : ℕ) : 0 < still f n :=
  prod_pos (fun i _ => h.zero i)

theorem still_anti : Antitone (still f) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [still,prod_range_succ]
  exact mul_le_of_le_one_right (h.still_pos n).le ((f n).le_one 0)

theorem survive : ∃ r, 0 < r ∧ Tendsto (still f) atTop (𝓝 r) := by
  refine positive_product h.zero (Summable.of_nonneg_of_le
    (fun n => sub_nonneg.mpr ((f n).le_one 0)) (fun n => (f n).move_cost) h.cost)

theorem inc (j : ℤ) : Monotone (fun n => (partialLaw f n).mass j/still f n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [div_le_div_iff₀ (h.still_pos n) (h.still_pos (n+1))]
  rw [show still f (n+1) = still f n * (f n).mass 0 by rw [still,still,prod_range_succ]]
  have hl := (partialLaw f n).plus_lower (f n) j 0
  rw [add_zero] at hl
  rw [mul_comm (still f n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (h.still_pos n).le

theorem uniform (n : ℕ) : (partialLaw f n).size ≤ ∑' i, (f i).size := by
  refine le_trans ?_ (h.cost.sum_le_tsum (range n) (fun i _ => (f i).size_nonneg))
  induction n with
  | zero => simp [partialLaw,size_point]
  | succ n ih =>
    rw [partialLaw,sum_range_succ]
    exact ((partialLaw f n).size_plus _).trans (add_le_add_left ih _)

end Active

end IntegerLaw

end
end HeatKernel.FirstFoot
