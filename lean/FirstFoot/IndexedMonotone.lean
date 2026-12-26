/-
Strict time and spatial comparisons for all left segments in a single argument.
-/
import FirstFoot.IndexedLimit
import FirstFoot.IndexedResult

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n j : ℕ} {D T : ℝ}

theorem left_mixed (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    HasDerivAt (Mixed.indexedSlope (n-1) j D) (2*((windingAt hj hn ht hD).mean-j)) T := by
  cases j with
  | zero => omega
  | succ p =>
    rw [Nat.cast_succ]
    exact Mixed.mixed_from p (by omega) ht hD.1 (left_open hj hn hD).2
      (windingAt_spec hj hn ht hD)

theorem left_mixed_neg (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    deriv (Mixed.indexedSlope (n-1) j D) T < 0 := by
  rw [(left_mixed hj hn ht hD).deriv]
  exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (left_mean hj hn ht hD).2)

theorem left_slope_strictAntiOn (hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) :
    StrictAntiOn (Mixed.indexedSlope (n-1) j D) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ ht => (left_mixed hj hn ht hD).continuousAt.continuousWithinAt)
    (fun _ ht => left_mixed_neg hj hn (interior_subset ht) hD)

theorem left_slope_neg (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    Mixed.indexedSlope (n-1) j D T < 0 := by
  cases j with
  | zero => omega
  | succ p =>
    exact SlopeLimit.indexed_neg p (by omega) hD.1 (left_open hj hn hD).2
      (left_slope_strictAntiOn hj hn hD) ht

theorem left_pos (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    0 < Mixed.indexedCorrected (n-1) j T D :=
  Mixed.indexed_corrected_pos j (by omega) ht hD.1 (left_open hj hn hD).2

theorem left_log_deriv (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    HasDerivAt (fun u => Real.log (Mixed.indexedCorrected (n-1) j T u)) (Mixed.indexedSlope (n-1) j D T) D := by
  cases j with
  | zero => omega
  | succ p =>
    exact (Mixed.indexed_corrected_deriv p (by omega) ht hD.1
      (left_open hj hn hD).2).differentiableAt.hasDerivAt

/-- At every inverse time the corrected profile falls all the way to the projection. -/
theorem left_strictAntiOn (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) :
    StrictAntiOn (Mixed.indexedCorrected (n-1) j T) (leftInterval n j) := by
  have h : StrictAntiOn (fun u => Real.log (Mixed.indexedCorrected (n-1) j T u)) (leftInterval n j) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun _ hu => (left_log_deriv hj hn ht hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [(left_log_deriv hj hn ht (interior_subset hu)).deriv]
      exact left_slope_neg hj hn ht (interior_subset hu)
  intro a ha b hb hab
  exact (Real.log_lt_log_iff (left_pos hj hn ht hb) (left_pos hj hn ht ha)).mp (h ha hb hab)

/-- Comparing two times gives a strict determinant inequality on the full rectangle. -/
theorem left_ratio (hj : 0 < j) (hn : 2*j+2 ≤ n) {a b : ℝ}
    (ha : a ∈ leftInterval n j) (hb : b ∈ leftInterval n j) (hab : a < b) :
    StrictAntiOn (fun t => Mixed.indexedCorrected (n-1) j t b / Mixed.indexedCorrected (n-1) j t a)
      (Set.Ioi 0) := by
  intro s hs t ht hst
  let f (u : ℝ) := Real.log (Mixed.indexedCorrected (n-1) j t u) - Real.log (Mixed.indexedCorrected (n-1) j s u)
  have hd (u : ℝ) (hu : u ∈ leftInterval n j) :
      HasDerivAt f (Mixed.indexedSlope (n-1) j u t - Mixed.indexedSlope (n-1) j u s) u :=
    (left_log_deriv hj hn ht hu).fun_sub (left_log_deriv hj hn hs hu)
  have hf : StrictAntiOn f (leftInterval n j) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [(hd u (interior_subset hu)).deriv]
      exact sub_neg.mpr (left_slope_strictAntiOn hj hn (interior_subset hu) hs ht hst)
  have hat := left_pos hj hn ht ha
  have hbt := left_pos hj hn ht hb
  have has := left_pos hj hn hs ha
  have hbs := left_pos hj hn hs hb
  apply (Real.log_lt_log_iff (div_pos hbt hat) (div_pos hbs has)).mp
  rw [Real.log_div hbt.ne' hat.ne',Real.log_div hbs.ne' has.ne']
  have h := hf ha hb hab
  unfold f at h
  linarith only [h]

end
end HeatKernel.FirstFoot
