/-
Exact time integral of the mean deficit, positive on the full left segment.
-/
import FirstFoot.SliceRegular

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory

variable {n j : ℕ} {D T : ℝ}

def leftDeficit (hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) (t : ℝ) :=
  if ht : 0 < t then (j:ℝ) - (windingAt hj hn ht hD).mean else 0

theorem left_deficit_pos (hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) (ht : 0 < T) :
    0 < leftDeficit hj hn hD T := by
  rw [leftDeficit,dif_pos ht]
  exact sub_pos.mpr (left_mean hj hn ht hD).2

theorem left_slope_limits (hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) :
    Tendsto (Mixed.indexedSlope (n-1) j D) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (Mixed.indexedSlope (n-1) j D) atTop (𝓝 (-SliceLimit.deficit (n-1) j D)) := by
  obtain ⟨hy,hu⟩ := left_open hj hn hD
  exact ⟨SliceLimit.start_slope hj (by omega) hy hu,
    SliceLimit.end_slope (by omega) (by omega) hy hu⟩

theorem left_integral (hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) :
    IntegrableOn (leftDeficit hj hn hD) (Set.Ioi 0) ∧
      2 * (∫ t in Set.Ioi (0:ℝ), leftDeficit hj hn hD t) = SliceLimit.deficit (n-1) j D := by
  obtain ⟨h0,hTop⟩ := left_slope_limits hj hn hD
  refine Sharp.integral_from_limits h0 hTop ?_ (fun _ ht => (left_deficit_pos hj hn hD ht).le)
  intro t ht
  apply (left_mixed hj hn ht hD).congr_deriv
  rw [leftDeficit,dif_pos ht]
  ring

theorem left_sharp (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    0 < -Mixed.indexedSlope (n-1) j D T ∧
      -Mixed.indexedSlope (n-1) j D T < SliceLimit.deficit (n-1) j D :=
  ⟨neg_pos.mpr (left_slope_neg hj hn ht hD),neg_lt.mp (Sharp.strict_end
    (left_slope_strictAntiOn hj hn hD) (left_slope_limits hj hn hD).2 ht)⟩

end
end HeatKernel.FirstFoot
