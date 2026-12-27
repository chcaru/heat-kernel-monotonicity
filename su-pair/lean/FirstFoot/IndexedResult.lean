/-
The unique winding law of the paper and its strict left-projection bound in the original variables.
-/
import FirstFoot.PaperIndex

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open ThetaRows

variable {n j : ℕ} {T D : ℝ}

theorem left_exists_unique (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T)
    (hD : D ∈ leftInterval n j) :
    ∃! q : IntegerLaw, LawFrom (n-1) (j-1) ht D q := by
  obtain ⟨q,hq,hu,_⟩ := left_segment hj hn ht hD
  exact ⟨q,hq,hu⟩

/-- L_j at any turn up to and including the projection. Only the CDF defines the law. -/
def windingAt (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    IntegerLaw :=
  (left_exists_unique hj hn ht hD).exists.choose

theorem windingAt_spec (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T)
    (hD : D ∈ leftInterval n j) : LawFrom (n-1) (j-1) ht D (windingAt hj hn ht hD) :=
  (left_exists_unique hj hn ht hD).exists.choose_spec

theorem left_mean (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    (windingAt hj hn ht hD).Full ∧ (windingAt hj hn ht hD).mean < j := by
  obtain ⟨q,_,hu,hf,he⟩ := left_segment hj hn ht hD
  rw [hu _ (windingAt_spec hj hn ht hD)]
  exact ⟨hf,he⟩

theorem left_paper (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j)
    {A : ℝ → ℤ → ℝ} (ha : Edge.Represents (n-1) T A) :
    Edge.IndexedLaw (n-1) j T D A (windingAt hj hn ht hD) :=
  (Edge.indexed_iff hj (by omega) ht (left_open hj hn hD) ha).mpr
    (windingAt_spec hj hn ht hD)

theorem left_paper_mean (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j)
    {A : ℝ → ℤ → ℝ} (ha : Edge.Represents (n-1) T A)
    {q : IntegerLaw} (hq : Edge.IndexedLaw (n-1) j T D A q) :
    q = windingAt hj hn ht hD ∧ q.Full ∧ q.mean < j := by
  have h := (Edge.indexed_iff hj (by omega) ht (left_open hj hn hD) ha).mp hq
  have he := (left_exists_unique hj hn ht hD).unique h (windingAt_spec hj hn ht hD)
  rw [he]
  exact ⟨rfl,left_mean hj hn ht hD⟩

theorem left_projection_mem (hj : 0 < j) (hn : 2*j+2 ≤ n) :
    (j:ℝ) / ((n-1:ℕ):ℝ) ∈ leftInterval n j :=
  ⟨div_pos (by positivity) (by exact_mod_cast (show 0 < n-1 by omega)),le_rfl⟩

def winding (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) : IntegerLaw :=
  windingAt hj hn ht (left_projection_mem hj hn)

theorem mean_lt_index (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) :
    (winding hj hn ht).mean < j :=
  (left_mean hj hn ht (left_projection_mem hj hn)).2

end
end HeatKernel.FirstFoot
