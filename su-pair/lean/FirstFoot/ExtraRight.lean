/-
For matching at equal labels, an extra source on the right makes the comparison strict.
-/
import FirstFoot.MatchedRun

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n m j i : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}

variable (a : Sym n T X) (b : Sym (n+1) T Y)
    (ha : ForceLaw X F) (hb : ForceLaw Y G) (ht : 0 < T)
include a b ha hb ht

theorem upper_force (hi : i < n/2) (he : X i ≤ Y i)
    (hm : ∀ l : ℕ, l < n/2 → Y l-X l ≤ Y i-X i) :
    F i < G i := by
  have hc := run_le (u := 0) (v := 0) a b (by omega) (by omega) hi he hm
  rw [at_left,at_left,Nat.add_zero] at hc
  have hx := a.pos i
  have hy := b.below (i := i) (by omega)
  have hp := pos (sub_pos.mpr hy) (sub_lt_self T (hx.trans_le he))
  rw [a.force_sum ha ht,b.force_sum hb ht]
  by_cases h : n%2=1
  · rw [if_pos h,if_neg (by omega : (n+1)%2 ≠ 1),
      show (n+1)/2=n/2+1 by omega,next]
    have hq := right_lower (hx.trans_le he).le
      (b.row.strict (show (i:ℤ) < ↑(n/2:ℕ) by omega))
      (b.below (by omega : n/2 < (n+1)/2)).le
    linarith only [hc,hp,hq,single hx he hy]
  · rw [if_neg h,if_pos (by omega : (n+1)%2 = 1),show (n+1)/2=n/2 by omega]
    linarith only [hc,hp]

end Interlace

end
end HeatKernel.FirstFoot
