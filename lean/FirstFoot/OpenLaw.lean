/-
The unique law and its mixed derivative on the whole open edge for each positive index.
-/
import FirstFoot.FreeIndexed
import FirstFoot.RightPaper

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open ThetaRows

variable {m j : ℕ} {T D : ℝ}

/-- The index here is the actual Laurent exponent. -/
def windingLaw (hm : 0 < m) (_hj : 0 < j) (ht : 0 < T) (hD : D ∈ Set.Ioo (0:ℝ) 1) :=
  (Gaussian.free_law (j-1) hm ht hD.1 hD.2).choose

theorem windingLaw_spec (hm : 0 < m) (hj : 0 < j) (ht : 0 < T) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    LawFrom m (j-1) ht D (windingLaw hm hj ht hD) ∧
    (∀ r, LawFrom m (j-1) ht D r → r = windingLaw hm hj ht hD) ∧
    (windingLaw hm hj ht hD).Full :=
  (Gaussian.free_law (j-1) hm ht hD.1 hD.2).choose_spec

theorem windingLaw_mixed (hm : 0 < m) (hj : 0 < j) (ht : 0 < T)
    (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (Mixed.indexedSlope m j D)
      (2*((windingLaw (by omega : 0 < m) hj ht hD).mean-j)) T := by
  cases j with
  | zero => omega
  | succ p =>
    rw [Nat.cast_succ]
    exact Mixed.mixed_from p hm ht hD.1 hD.2 (windingLaw_spec (show 0 < m by omega) hj ht hD).1

theorem windingLaw_center (hj : 0 < j) (ht : 0 < T) :
    (windingLaw (show 0 < 2*j by omega) hj ht (show (1:ℝ)/2 ∈ Set.Ioo 0 1 by norm_num)).mean = j := by
  have h := (windingLaw_mixed (show 0 < 2*j by omega) hj ht
    (show (1:ℝ)/2 ∈ Set.Ioo 0 1 by norm_num)).unique (central_mixed hj ht)
  linarith only [h]

end
end HeatKernel.FirstFoot
