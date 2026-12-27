/-
The sharp segment and ratio results directly on the matrix group.
-/
import FirstFoot.CentralCorrection

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Central
noncomputable section

open ThetaRows Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {m : ℕ} {j : ℤ} {D T t : ℝ}

variable {k n : ℕ} {a b : ℝ}

theorem left_segment (hk : 0 < k) (hn : 2*k+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n k) :
    let S := score (n-1) k D
    S T < 0 ∧ deriv S T < 0 ∧
    HasDerivAt S (2*((windingAt hk hn ht hD).mean-k)) T ∧
    Set.BijOn S (Set.Ioi 0) (Set.Ioo (-SliceLimit.deficit (n-1) k D) 0) := by
  intro S
  have hh := left_open hk hn hD
  have he := score_event (by omega : 0 < n-1) k ht hh
  refine ⟨?_,?_,(left_mixed hk hn ht hD).congr_of_eventuallyEq he,
    (left_slope_range hk hn hD).congr (score_eq (by omega) k hh)⟩
  · change score (n-1) k D T < 0
    rw [he.eq_of_nhds]
    exact left_slope_neg hk hn ht hD
  · change deriv (score (n-1) k D) T < 0
    rw [he.deriv_eq]
    exact left_mixed_neg hk hn ht hD

theorem left_spatial (hk : 0 < k) (hn : 2*k+2 ≤ n) (ht : 0 < T) :
    StrictAntiOn (corrected (n-1) k T) (leftInterval n k) := by
  intro a ha b hb hab
  rw [corrected_eq _ _ ht (left_open hk hn ha),corrected_eq _ _ ht (left_open hk hn hb)]
  exact mul_lt_mul_of_pos_left (left_strictAntiOn hk hn ht ha hb hab)
    (multiplier_pos _ (PhysicalTime.inverse_pos ht))

theorem left_ratios (hk : 0 < k) (hn : 2*k+2 ≤ n)
    (ha : a ∈ leftInterval n k) (hb : b ∈ leftInterval n k) (hab : a < b) :
    StrictAntiOn (ratio (n-1) k a b) (Set.Ioi 0) ∧
    Set.BijOn (ratio (n-1) k a b) (Set.Ioi 0) (Set.Ioo (SliceLimit.model (n-1) k b / SliceLimit.model (n-1) k a) 1) := by
  have he := ratio_eq (n-1) k (left_open hk hn ha) (left_open hk hn hb)
  refine ⟨?_,(left_ratio_range hk hn ha hb hab).congr he⟩
  intro s hs t ht hst
  rw [← he hs,← he ht]
  exact left_ratio hk hn ha hb hab hs ht hst

theorem right_segment (hk : k < n-1) (hn : n ≤ 2*k) (ht : 0 < T) (hD : D ∈ rightInterval n k) :
    let S := score (n-1) k D
    0 < S T ∧ 0 < deriv S T ∧
    HasDerivAt S (2*((windingRight hk hn ht hD).mean-k)) T ∧
    Set.BijOn S (Set.Ioi 0) (Set.Ioo 0 (-SliceLimit.deficit (n-1) k D)) := by
  intro S
  have hh := right_open hk hn hD
  have he := score_event (by omega : 0 < n-1) k ht hh
  refine ⟨?_,?_,(right_mixed hk hn ht hD).congr_of_eventuallyEq he,
    (right_slope_range hk hn hD).congr (score_eq (by omega) k hh)⟩
  · change 0 < score (n-1) k D T
    rw [he.eq_of_nhds]
    exact right_slope_pos hk hn ht hD
  · change 0 < deriv (score (n-1) k D) T
    rw [he.deriv_eq]
    exact right_mixed_pos hk hn ht hD

theorem right_spatial (hk : k < n-1) (hn : n ≤ 2*k) (ht : 0 < T) :
    StrictMonoOn (corrected (n-1) k T) (rightInterval n k) := by
  intro a ha b hb hab
  rw [corrected_eq _ _ ht (right_open hk hn ha),corrected_eq _ _ ht (right_open hk hn hb)]
  exact mul_lt_mul_of_pos_left (right_strictMonoOn hk hn ht ha hb hab)
    (multiplier_pos _ (PhysicalTime.inverse_pos ht))

theorem right_ratios (hk : k < n-1) (hn : n ≤ 2*k)
    (ha : a ∈ rightInterval n k) (hb : b ∈ rightInterval n k) (hab : a < b) :
    StrictMonoOn (ratio (n-1) k a b) (Set.Ioi 0) ∧
    Set.BijOn (ratio (n-1) k a b) (Set.Ioi 0) (Set.Ioo 1 (SliceLimit.model (n-1) k b / SliceLimit.model (n-1) k a)) := by
  have he := ratio_eq (n-1) k (right_open hk hn ha) (right_open hk hn hb)
  refine ⟨?_,(right_ratio_range hk hn ha hb hab).congr he⟩
  intro s hs t ht hst
  rw [← he hs,← he ht]
  exact right_ratio hk hn ha hb hab hs ht hst

end
end HeatKernel.FirstFoot.Central
