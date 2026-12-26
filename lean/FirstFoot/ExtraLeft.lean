/-
For the other matching, account for the extra pair at the beginning of the larger row.
-/
import FirstFoot.ExtraRight

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n m j i : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}

variable (a : Sym n T X) (b : Sym (n+1) T Y)
    (ha : ForceLaw X F) (hb : ForceLaw Y G) (ht : 0 < T)
include a b ha hb ht

theorem lower_force (hi : i < (n+1)/2-1) (he : Y (↑(i+1:ℕ)) ≤ X i)
    (hm : ∀ l : ℕ, l < (n+1)/2-1 → X l-Y (↑(l+1:ℕ)) ≤ X i-Y (↑(i+1:ℕ))) :
    G (↑(i+1:ℕ)) < F i := by
  let p := (n+1)/2-1
  have hc := run_le (u := 1) (v := 0) b a (by omega) (by omega) hi he hm
  rw [at_left,Nat.add_zero] at hc
  have hx := b.pos (i+1)
  have hy := a.below (i := i) (by omega)
  have hp := pos (sub_pos.mpr hy) (sub_lt_self T (hx.trans_le he))
  have hl := left_neg (b.pos 0).le (b.row.strict (show (↑(0:ℕ):ℤ) < ↑(i+1:ℕ) by omega))
    (he.trans_lt hy)
  rw [Nat.cast_zero] at hl
  rw [a.force_sum ha ht,b.force_sum hb ht,show (n+1)/2=p+1 by omega,start]
  change run p 1 T Y (Y (↑(i+1:ℕ))) ≤ core p T X (X i) at hc
  by_cases h : n%2=1
  · rw [if_pos h,if_neg (by omega : (n+1)%2 ≠ 1),show n/2=p by omega]
    linarith only [hc,hp,hl]
  · rw [if_neg h,if_pos (by omega : (n+1)%2 = 1),show n/2=p+1 by omega,next]
    have hq := right_lower (hx.trans_le he).le
      (a.row.strict (show (i:ℤ) < p by omega)) (a.below (by omega : p < n/2)).le
    linarith only [hc,hp,hl,hq,single hx he hy]

end Interlace

end
end HeatKernel.FirstFoot
