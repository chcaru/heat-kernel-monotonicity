/-
The lower array lies below the chosen comparison center, including at the first split.
-/
import FirstFoot.FoldRange

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n : ℕ} {T : ℝ} (A : Trajectory n) (B : Trajectory (n+1))
    (ha : A.flatEnd) (hb : B.flatEnd)
include ha hb

theorem one_below {k : ℤ} (hk : 0 ≤ k) (hk' : k ≤ n) (ht : 0 < T) :
    A.X T (k-1) < B.X T k := by
  rcases hk.eq_or_lt with rfl|h
  · have hv := A.reciprocal ha ht 0
    rw [sub_zero] at hv
    rw [zero_sub,hv]
    have hx := (sym A ha ht).pos 0
    have hy := (sym B hb ht).pos 0
    rw [Nat.cast_zero] at hx hy
    linarith only [hx,hy]
  have he := (interlace A B ha hb (i := (k-1).toNat) (by omega) ht).2
  rwa [show (↑(k-1).toNat:ℤ)=k-1 by omega,
    show (↑((k-1).toNat+1:ℕ):ℤ)=k by omega] at he

theorem cover {l : ℤ} (hl : 0 ≤ l) (hn : 2*l+1 ≤ n)
    (ht : 0 < T) (k : ℤ) :
    pairCenter (A.X T) (2*l-1) k < pairCenter (B.X T) (2*l+1) (l+1) := by
  have hf := A.flat_folds (a := 2*l-1) (by omega) (by omega) ha ht
  have hr := hf.range (A.row T ht) (by omega) (l := l) (by omega) rfl
  refine (hr k).2.trans_lt ?_
  unfold pairCenter
  rw [show 2*l-1-l=l-1 by ring,show 2*l+1-(l+1)=l by ring]
  have hc := one_below A B ha hb (k := l+1) (by omega) (by omega) ht
  rw [add_sub_cancel_right] at hc
  linarith only [hc,one_below A B ha hb hl (by omega) ht]

end Interlace

end
end HeatKernel.FirstFoot
