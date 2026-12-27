/-
A strict reflected ordering compares arcs of any common number of gaps, even if they overlap.
-/
import FirstFoot.StrictRank

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ArcRank

variable {n : ℕ} {X : ℤ → ℝ} {T : ℝ} {i j a l : ℤ}

def block (X : ℤ → ℝ) (l i : ℤ) := X (i+l)-X i

theorem compare (hr : OrderedLift n T X)
    (hf : StrictAntiOn (pairCenter X a) ↑(representatives n a))
    (ha : i+j+l = a) (hij : i < j) (hji : j < i+n) (hl : 0 < l) (hu : l < n) :
    block X l j < block X l i := by
  let u := max j (i+l)
  let v := min (j+l) (i+n)
  have he : pairCenter X a u = (X j + X (i+l))/2 := by
    unfold pairCenter u
    rcases le_total (i+l) j with h|h
    · rw [max_eq_left h,show a-j=i+l by omega]
    rw [max_eq_right h,show a-(i+l)=j by omega,add_comm]
  have hh : pairCenter X a v = (X (j+l) + X i)/2 := by
    unfold pairCenter v
    rcases le_total (j+l) (i+n) with h|h
    · rw [min_eq_left h,show a-(j+l)=i by omega]
    rw [min_eq_right h,show a-(i+n)=j+l-n by omega,hr.shift i,hr.shift_sub]
    ring
  have h := @hf u (mem_reps.mpr (by unfold u; omega)) v
    (mem_reps.mpr (by unfold v; omega)) (by unfold u v; omega)
  unfold block
  linarith only [he,hh,h]

end ArcRank

end
end HeatKernel.FirstFoot
