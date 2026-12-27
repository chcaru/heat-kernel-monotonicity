/-
The printed CDF on the right, for any nonzero normalization with arbitrary turn dependence.
-/
import FirstFoot.RightRange

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n j : ℕ} {T D : ℝ} {A : ℝ → ℤ → ℝ}

theorem right_paper (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T)
    (hD : D ∈ rightInterval n j) (ha : Edge.Represents (n-1) T A) :
    Edge.IndexedLaw (n-1) j T D A (windingRight hj hn ht hD) :=
  (Edge.indexed_iff (by omega) (by omega) ht (right_open hj hn hD) ha).mpr
    (right_spec hj hn ht hD)

theorem right_paper_mean (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T)
    (hD : D ∈ rightInterval n j) (ha : Edge.Represents (n-1) T A)
    {q : IntegerLaw} (hq : Edge.IndexedLaw (n-1) j T D A q) :
    q = windingRight hj hn ht hD ∧ q.Full ∧ (j:ℝ) < q.mean := by
  have h := (Edge.indexed_iff (by omega) (by omega) ht (right_open hj hn hD) ha).mp hq
  have he := h.unique (DualHeat.lower_exists_unique (by omega) ht) (right_spec hj hn ht hD)
  rw [he]
  exact ⟨rfl,right_mean hj hn ht hD⟩

end
end HeatKernel.FirstFoot
