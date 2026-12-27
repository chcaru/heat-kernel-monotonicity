/-
The exact intervals attained by the corrected slope and ratio as inverse time runs through the positive half-line.
-/
import FirstFoot.IndexedIntegral

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n j : ℕ} {D T a b : ℝ}

theorem left_slope_range (hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) :
    Set.BijOn (Mixed.indexedSlope (n-1) j D) (Set.Ioi 0)
      (Set.Ioo (-SliceLimit.deficit (n-1) j D) 0) :=
  Sharp.bijective (fun _ ht => (left_mixed hj hn ht hD).continuousAt.continuousWithinAt)
    (left_slope_strictAntiOn hj hn hD) (left_slope_limits hj hn hD).1 (left_slope_limits hj hn hD).2

theorem left_ratio_limits (hj : 0 < j) (hn : 2*j+2 ≤ n)
    (ha : a ∈ leftInterval n j) (hb : b ∈ leftInterval n j) (hab : a < b) :
    let R := fun t => Mixed.indexedCorrected (n-1) j t b / Mixed.indexedCorrected (n-1) j t a
    Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto R atTop (𝓝 (SliceLimit.model (n-1) j b / SliceLimit.model (n-1) j a)) := by
  obtain ⟨h₀,h₁⟩ := left_open hj hn ha
  obtain ⟨h₂,h₃⟩ := left_open hj hn hb
  exact ⟨SlopeLimit.corrected_ratio j (by omega) h₀ h₃ hab,
    SliceLimit.end_ratio (by omega) (by omega) h₀ h₁ h₂ h₃⟩

theorem left_ratio_range (hj : 0 < j) (hn : 2*j+2 ≤ n)
    (ha : a ∈ leftInterval n j) (hb : b ∈ leftInterval n j) (hab : a < b) :
    Set.BijOn (fun t => Mixed.indexedCorrected (n-1) j t b / Mixed.indexedCorrected (n-1) j t a)
      (Set.Ioi 0) (Set.Ioo (SliceLimit.model (n-1) j b / SliceLimit.model (n-1) j a) 1) := by
  have hl := left_ratio_limits hj hn ha hb hab
  refine Sharp.bijective ?_ (left_ratio hj hn ha hb hab) hl.1 hl.2
  intro s hs
  exact ((SliceLimit.continuous_value (n-1) j hs b).div
    (SliceLimit.continuous_value (n-1) j hs a) (left_pos hj hn hs ha).ne').continuousWithinAt

end
end HeatKernel.FirstFoot
