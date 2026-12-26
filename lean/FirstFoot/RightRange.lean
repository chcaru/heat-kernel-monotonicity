/-
Reflection of the spatial and mixed comparisons, with exact ratio limits.
-/
import FirstFoot.RightIntegral

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n j : ℕ} {a b T D : ℝ}

theorem right_pos (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :
    0 < Mixed.indexedCorrected (n-1) j T D :=
  Mixed.indexed_corrected_pos j (by omega) ht (right_open hj hn hD).1 hD.2

theorem right_strictMonoOn (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) :
    StrictMonoOn (Mixed.indexedCorrected (n-1) j T) (rightInterval n j) := by
  intro a ha b hb hab
  have h := left_strictAntiOn (by omega) (by omega) ht (right_reflect hj hb) (right_reflect hj ha)
    (sub_lt_sub_left hab 1)
  rwa [Mixed.reverse_corrected (by omega) hj.le ht,Mixed.reverse_corrected (by omega) hj.le ht] at h

theorem right_ratio (hj : j < n-1) (hn : n ≤ 2*j)
    (ha : a ∈ rightInterval n j) (hb : b ∈ rightInterval n j) (hab : a < b) :
    StrictMonoOn (fun t => Mixed.indexedCorrected (n-1) j t b / Mixed.indexedCorrected (n-1) j t a)
      (Set.Ioi 0) := by
  intro s hs t ht hst
  have h := left_ratio (by omega) (by omega) (right_reflect hj hb) (right_reflect hj ha)
    (sub_lt_sub_left hab 1) hs ht hst
  simp only [Mixed.reverse_corrected (by omega) hj.le hs,Mixed.reverse_corrected (by omega) hj.le ht] at h
  rw [div_lt_div_iff₀ (right_pos hj hn ht hb) (right_pos hj hn hs hb)] at h
  rw [div_lt_div_iff₀ (right_pos hj hn hs ha) (right_pos hj hn ht ha)]
  rwa [mul_comm,mul_comm (Mixed.indexedCorrected _ _ t b)]

theorem right_ratio_range (hj : j < n-1) (hn : n ≤ 2*j)
    (ha : a ∈ rightInterval n j) (hb : b ∈ rightInterval n j) (hab : a < b) :
    Set.BijOn (fun t => Mixed.indexedCorrected (n-1) j t b / Mixed.indexedCorrected (n-1) j t a)
      (Set.Ioi 0) (Set.Ioo 1 (SliceLimit.model (n-1) j b / SliceLimit.model (n-1) j a)) := by
  obtain ⟨h₀,h₁⟩ := right_open hj hn ha
  obtain ⟨h₂,h₃⟩ := right_open hj hn hb
  refine Sharp.increasing ?_ (right_ratio hj hn ha hb hab) (SlopeLimit.corrected_ratio j (by omega) h₀ h₃ hab)
    (SliceLimit.end_ratio (by omega) hj.le h₀ h₁ h₂ h₃)
  intro s hs
  exact ((SliceLimit.continuous_value (n-1) j hs b).div
    (SliceLimit.continuous_value (n-1) j hs a) (right_pos hj hn hs ha).ne').continuousWithinAt

end
end HeatKernel.FirstFoot
