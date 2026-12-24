/-
Deleting one factor from a finite or infinite convolution.
-/
import FirstFoot.RestrictedSum

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def omitAt (f : ℕ → IntegerLaw) (i j : ℕ) := if j = i then point else f j

variable {f : ℕ → IntegerLaw} (h : Active f)

include h in
theorem Active.omit (i : ℕ) : Active (omitAt f i) := by
  constructor
  · intro j
    by_cases he : j = i
    · simp [omitAt,he,point]
    simpa [omitAt,he] using h.zero j
  refine Summable.of_nonneg_of_le (fun j => (omitAt f i j).size_nonneg) ?_ h.cost
  intro j
  by_cases he : j = i
  · simpa [omitAt,he,size_point] using (f i).size_nonneg
  simp [omitAt,he]

theorem omit_before {i n : ℕ} (hin : n ≤ i) :
    partialLaw (omitAt f i) n = partialLaw f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialLaw,partialLaw,ih (by omega),omitAt,if_neg (by omega)]

theorem omit_after {i n : ℕ} (hin : i < n) :
    partialLaw f n = (f i).plus (partialLaw (omitAt f i) n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.le_of_lt_succ hin).eq_or_lt with he|he
    · subst n
      rw [partialLaw,partialLaw,omit_before le_rfl,omitAt,if_pos rfl,plus_point,plus_swap]
    rw [partialLaw,partialLaw,ih he,omitAt,if_neg he.ne',plus_assoc]

namespace Active

include h

theorem take_out (i : ℕ) :
    h.law = (f i).plus (h.omit i).law := by
  apply ext_mass
  intro j
  refine tendsto_nhds_unique (h.conv.entries j) ?_
  refine ((f i).plus_tendsto (h.omit i).conv.entries j).congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [omit_after (f := f) hn]

end Active

variable (q : IntegerLaw)

theorem restrict_finite (f : ℕ → IntegerLaw) (n : ℕ) :
    (partialLaw f n).restricted q =
      ∑ i ∈ range n, (f i).restricted (q.plus (partialLaw (omitAt f i) n)) := by
  induction n generalizing q with
  | zero => rw [partialLaw,restricted_point,sum_range_zero]
  | succ n ih =>
    rw [partialLaw,restricted_plus,ih,sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [partialLaw,omitAt,if_neg (mem_range.mp hi).ne',plus_swap (f n) q,plus_assoc,
        plus_swap (f n) (partialLaw (omitAt f i) n)]
    rw [partialLaw,omit_before le_rfl,omitAt,if_pos rfl,plus_point,plus_swap]

theorem Active.restrict_sum :
    HasSum (fun i => (f i).restricted (q.plus (h.omit i).law)) (h.law.restricted q) := by
  let u := fun n i => if i < n then (f i).restricted (q.plus (partialLaw (omitAt f i) n)) else 0
  have ht (i : ℕ) : Tendsto (fun n => u n i) atTop
      (𝓝 ((f i).restricted (q.plus (h.omit i).law))) := by
    refine ((f i).restricted_tendsto (q.plus_tendsto (h.omit i).conv.entries)).congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [u,hn]
  have hb (n i : ℕ) : ‖u n i‖ ≤ (f i).size := by
    rw [Real.norm_eq_abs]
    by_cases hi : i < n
    · simpa [u,hi] using (f i).restricted_bound (q.plus (partialLaw (omitAt f i) n))
    simpa [u,hi] using (f i).size_nonneg
  have hs := tendsto_tsum_of_dominated_convergence h.cost ht (Eventually.of_forall hb)
  have he (n : ℕ) : ∑' i, u n i = (partialLaw f n).restricted q := by
    rw [tsum_eq_sum (s := range n) (fun i hi => if_neg (mt mem_range.mpr hi)),restrict_finite]
    exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have hu := tendsto_nhds_unique (hs.congr he) (q.restricted_limit h.conv.entries)
  rw [← hu]
  refine Summable.hasSum (Summable.of_norm_bounded h.cost fun i => ?_)
  rw [Real.norm_eq_abs]
  exact restricted_bound _ _

end IntegerLaw

end
end HeatKernel.FirstFoot
