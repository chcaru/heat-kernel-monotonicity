/-
Evenness halves the signed period mass, retaining the entire index contribution.
-/
import FirstFoot.SlideEnds
import FirstFoot.RayTile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open MeasureTheory Contour
open scoped Interval

theorem exact_half_int {n p : ℕ} {T : ℝ} (m : Motion n (p+1)) (ht : 0 < T) :
    let f := count (m.localX T) 0 (m.leftEnd T)
    IntegrableOn f (Set.Ioc 0 T) ∧ (∫ t in Set.Ioc 0 T, f t) = -m.gain T := by
  intro f
  obtain ⟨hi,hs⟩ := period_int (m.local_row ht).toOrderedLift ht (m.leftEnd T)
  have h0 : -T ≤ (0:ℝ) := by linarith
  have ha := hi.mono_set (Set.Ioc_subset_Ioc le_rfl ht.le)
  have hb := hi.mono_set (Set.Ioc_subset_Ioc h0 le_rfl)
  have he : (fun z => f (-z)) = f := funext (Count.even _ _ _)
  have h1 := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := T) f
  rw [he,neg_zero,intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le h0] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr ha)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hb)
  rw [intervalIntegral.integral_of_le h0,intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_of_le (h0.trans ht.le),hs] at h2
  refine ⟨hb,?_⟩
  unfold f at *
  unfold Motion.localX at h2
  rw [slide_intervals (m.row T ht).toOrderedLift p,m.total_position ht] at h2
  unfold Motion.localX Motion.gain
  unfold Motion.localX at h1
  linarith only [h1,h2]

end RayCount

end
end HeatKernel.FirstFoot
