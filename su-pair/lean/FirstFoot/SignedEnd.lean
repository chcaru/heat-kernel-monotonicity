/-
At infinity one residue carries the entire mass. Each other residue has the same sharp first term.
-/
import FirstFoot.SignedStart

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open SlopeLimit

variable {m j k : ℕ} {D T : ℝ}

theorem end_mass (hm : 0 < m) (hj : j < m) (hD : D ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun t => t*mass m D t j) atTop (𝓝 (1/(2*D*(1-D)))) := by
  have h := accumulated_end hm hj.le (show j+1 ≤ m from hj) hD
  rw [Nat.cast_succ,Nat.cast_succ,add_sub_cancel_left] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [mass,mul_div_cancel₀ _ ht.ne']

theorem end_last (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun t => t*(1-mass m D t m)) atTop (𝓝 (m/(2*D*(1-D)))) := by
  have h := accumulated_end hm (Nat.zero_le m) (le_refl m) hD
  rw [Nat.cast_zero,Nat.cast_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (terminal_block hm ht hD).symm

theorem concentrate (hm : 0 < m) (hj : j ≤ m) (hD : D ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun t => mass m D t j) atTop (𝓝 (if j = m then 1 else 0)) := by
  rcases hj.eq_or_lt with rfl|h
  · rw [if_pos rfl]
    have h := ((end_last hm hD).div_atTop tendsto_id).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [id,mul_div_cancel_left₀ _ ht.ne',sub_sub_cancel]
  rw [if_neg h.ne]
  refine ((end_mass hm h hD).div_atTop tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id,mul_div_cancel_left₀ _ ht.ne']

end SignedChange

end
end HeatKernel.FirstFoot
