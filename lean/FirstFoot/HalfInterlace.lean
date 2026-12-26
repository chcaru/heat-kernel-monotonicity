/-
Apply the barrier in the two open half periods.
-/
import FirstFoot.MatchingBarrier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n i : ℕ} {T : ℝ} (A : Trajectory n) (B : Trajectory (n+1))
    (ha : A.flatEnd) (hb : B.flatEnd)
include ha hb

theorem first (hi : i < n/2) (ht : 0 < T) :
    B.X T i < A.X T i :=
  compare A B ha hb (n/2) id id (by intro i h; simp; omega) (by intro i h; simp; omega)
    (fun _ h t h₀ => upper_force (sym A ha h₀) (sym B hb h₀) (A.law t h₀)
      (B.law t h₀) h₀ h) hi ht

theorem second_match (hi : i < (n+1)/2-1) (ht : 0 < T) :
    A.X T i < B.X T (↑(i+1:ℕ)) :=
  compare B A hb ha ((n+1)/2-1) (fun l => l+1) id
    (by intro i h; omega) (by intro i h; simp; omega)
    (fun _ h t h₀ => lower_force (sym A ha h₀) (sym B hb h₀) (A.law t h₀)
      (B.law t h₀) h₀ h) hi ht

theorem center (hi : i < n) (hc : n/2 ≤ i) (hd : 2*i ≤ n) (ht : 0 < T) :
    B.X T i < A.X T i := by
  have a := sym A ha ht
  have b := sym B hb ht
  rcases lt_or_eq_of_le hd with h|h
  · have he : A.X T i = T := by simpa only [show n/2=i by omega] using a.middle (by omega)
    exact (b.below (i := i) (by omega)).trans_eq he.symm
  have he : B.X T i = T := by
    simpa only [show (n+1)/2=i by omega] using b.middle (by omega)
  have hv := a.below (i := n-1-i) (by omega)
  rw [a.reflected i hi] at hv
  linarith only [he,hv]

end Interlace

end
end HeatKernel.FirstFoot
