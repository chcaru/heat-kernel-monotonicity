/-
The finite-interval identity for an arbitrary positive winding index.
-/
import FirstFoot.SignedDerivative

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

variable {m j : ℕ} {D a b : ℝ}

def loss (hm : 0 < m) (hj : 0 < j) (hD : D ∈ Ioo (0:ℝ) 1) (t : ℝ) :=
  if ht : 0 < t then (j:ℝ) - (windingLaw (show 0 < m by omega) hj ht hD).mean else 0

theorem exact_derivative (hm : 0 < m) (hj : 0 < j) (hD : D ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Mixed.indexedSlope m j D) (-2*loss hm hj hD t) t := by
  apply (windingLaw_mixed hm hj ht hD).congr_deriv
  rw [loss,dif_pos ht]
  ring

theorem finite (hm : 0 < m) (hj : 0 < j) (hD : D ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (loss hm hj hD) volume a b ∧
    2 * (∫ t in a..b, loss hm hj hD t) =
      Mixed.indexedSlope m j D a - Mixed.indexedSlope m j D b := by
  have hu : uIcc a b ⊆ Ioi (0:ℝ) :=
    fun _ h => lt_of_lt_of_le (lt_min ha hb) h.1
  have hi := (integral_score hm hj hD).integrableOn_compact_subset hu isCompact_uIcc
  have he : IntervalIntegrable (loss hm hj hD) volume a b := by
    rw [intervalIntegrable_iff]
    have hi' : IntegrableOn (fun x => deriv (Mixed.indexedSlope m j D) x / (-2)) (uIcc a b) volume :=
      hi.div_const (-2)
    refine (hi'.mono_set uIoc_subset_uIcc).congr_fun ?_ measurableSet_uIoc
    intro t ht
    dsimp only
    rw [(exact_derivative hm hj hD (hu (uIoc_subset_uIcc ht))).deriv]
    ring
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Mixed.indexedSlope m j D) (f' := fun t => -2*loss hm hj hD t)
    (fun _ hs => exact_derivative hm hj hD (hu hs)) (he.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hx
  exact ⟨he,by linarith only [hx]⟩

end SignedChange

end
end HeatKernel.FirstFoot
