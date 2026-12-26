/-
Local bounds on the rates in logarithmic time and the resulting quotient rule.
-/
import FirstFoot.SignedBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Mixed

variable {t : ℝ}

theorem rate_bound (U : Gaussian.Series) (ht : 0 < t) (k : ℤ) :
    BoundedAt (fun u => rate U u k) t := by
  obtain ⟨v,_,hv⟩ := U.bound_d (|log t|+1) 0
  have h : BoundedAt (fun u => U.d (log u) k) t := by
    refine ⟨v k,?_⟩
    filter_upwards [(continuousAt_log ht.ne').abs.eventually
      (gt_mem_nhds (lt_add_one |log t|))] with u hu
    simpa [stretch] using hv k (log u) hu.le
  exact (bounded (continuousAt_id.inv₀ ht.ne')).mul h

theorem change_bound (U V : Gaussian.Series) (ht : 0 < t) (hu : atTime U t 0 ≠ 0) :
    BoundedAt (fun u => change U V u 0) t := by
  have ha := (rate_entry U ht 0).continuousAt
  have hb := (ratio_deriv U V ht hu).continuousAt
  exact (bounded (ha.inv₀ hu)).mul
    ((rate_bound V ht 0).sub ((bounded hb).mul (rate_bound U ht 0)))

theorem level_bound {m : ℕ} {y : ℝ} (p : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hD : y ∈ Ioo (0:ℝ) 1) :
    BoundedAt (fun u => deriv (score m (y+p)) u) t := by
  have hn : atTime (rowA m 0 (y+p)) t 0 ≠ 0 := by
    rw [rowA_zero _ ht]
    exact neg_ne_zero.mpr (one_ne p hm ht hD.1 hD.2)
  refine (change_bound _ (rowB m 0 (y+p)) ht hn).congr ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  exact (translated_deriv p hm hu hD.1 hD.2 0).deriv

end SignedChange

end
end HeatKernel.FirstFoot
