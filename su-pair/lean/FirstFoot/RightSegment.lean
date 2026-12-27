/-
Every segment on the right, from its projection up to the open endpoint.
-/
import FirstFoot.ReverseLabels
import FirstFoot.IndexedResult

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open ThetaRows

variable {j n : ℕ} {T D : ℝ}

def rightInterval (n j : ℕ) := Set.Ico ((j:ℝ)/((n-1:ℕ):ℝ)) 1

theorem right_reflect (hj : j < n-1) (hD : D ∈ rightInterval n j) :
    1-D ∈ leftInterval n (n-1-j) := by
  have hm : (0:ℝ) < ↑(n-1:ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
  refine ⟨sub_pos.mpr hD.2,?_⟩
  rw [Nat.cast_sub hj.le,sub_div,div_self hm.ne']
  exact sub_le_sub_left hD.1 _

theorem right_open (hj : j < n-1) (hn : n ≤ 2*j) (hD : D ∈ rightInterval n j) :
    0 < D ∧ D < 1 := by
  have h := (left_open (by omega) (by omega) (right_reflect hj hD)).2
  exact ⟨by linarith only [h],hD.2⟩

def windingRight (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :=
  (windingAt (by omega) (by omega) ht (right_reflect hj hD)).reflectAt (n-1)

theorem right_spec (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :
    LawFrom (n-1) (j-1) ht D (windingRight hj hn ht hD) := by
  have hd := right_reflect hj hD
  have h := (windingAt_spec (by omega) (by omega) ht hd).reflect
    (by omega) (by omega) (by omega) (left_open (by omega) (by omega) hd)
  rw [Nat.sub_sub_self hj.le,sub_sub_cancel] at h
  exact h

theorem right_mean (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :
    (windingRight hj hn ht hD).Full ∧ (j:ℝ) < (windingRight hj hn ht hD).mean := by
  obtain ⟨hf,he⟩ := left_mean (by omega) (by omega) ht (right_reflect hj hD)
  rw [Nat.cast_sub hj.le] at he
  refine ⟨hf.reflect (n-1),?_⟩
  rw [windingRight,IntegerLaw.reflect_mean]
  linarith only [he]

theorem right_segment (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :
    ∃ q : IntegerLaw, LawFrom (n-1) (j-1) ht D q ∧
      (∀ r, LawFrom (n-1) (j-1) ht D r → r = q) ∧ q.Full ∧ (j:ℝ) < q.mean := by
  have h := right_spec hj hn ht hD
  exact ⟨_,h,fun _ he => he.unique (DualHeat.lower_exists_unique (by omega) ht) h,
    right_mean hj hn ht hD⟩

end
end HeatKernel.FirstFoot
