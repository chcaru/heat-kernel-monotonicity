/-
The wrapped odd force decreases strictly between successive poles.
-/
import FirstFoot.ImageSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {T x y h k : ℝ}

abbrev wf (T : ℝ) := wrapped T force

theorem odd (T x : ℝ) : wf T (-x) = -wf T x := wrapped_neg forceInteraction T x

theorem reflect (T x : ℝ) : wf T (2*T-x) = -wf T x := by
  rw [sub_eq_neg_add,show wf T (-x+2*T) = wf T (-x) from wrapped_shift _ _ _, odd]

theorem half (T : ℝ) : wf T T = 0 := by
  have hi := reflect T T
  rw [show 2*T-T=T by ring] at hi
  linarith only [hi]

theorem side_strict (ht : 0 < T) (hx : 0 < x) (h : x < y) :
    (∑' i, side T y i) < ∑' i, side T x i := by
  refine hasSum_lt (i := (0:ℕ)) ?_ ?_ (side_sum (hx.trans h) ht).hasSum
    (side_sum hx ht).hasSum
  · intro i
    have hv : 0 ≤ (i:ℝ)*(2*T) := by positivity
    exact force_anti (add_pos_of_pos_of_nonneg hx hv)
      (add_pos_of_pos_of_nonneg (hx.trans h) hv) (by linarith)
  simp only [side,Nat.cast_zero,zero_mul,add_zero]
  exact sub_pos.mp ((mul_pos (stiffness_pos (hx.trans h)) (sub_pos.mpr h)).trans_le
    (force_difference hx h.le))

theorem strict (hx : 0 < x) (hy : y < 2*T) (h : x < y) :
    wf T y < wf T x := by
  have ht : 0 < T := by linarith
  rw [show wf T y = _ from (parts (hx.trans h) hy).tsum_eq,
      show wf T x = _ from (parts hx (h.trans hy)).tsum_eq]
  exact sub_lt_sub (side_strict ht hx h) (side_strict ht (sub_pos.mpr hy) (by linarith))

theorem anti (hx : 0 < x) (hy : y < 2*T) (h : x ≤ y) :
    wf T y ≤ wf T x :=
  h.eq_or_lt.elim (fun he => by rw [he]) (fun hl => (strict hx hy hl).le)

theorem pos (hx : 0 < x) (hx' : x < T) : 0 < wf T x := by
  simpa only [half] using strict hx (show T < 2*T by linarith) hx'

def duo (T x h : ℝ) := wf T (h-x)-wf T (h+x)

theorem reverse (T x h : ℝ) : duo T (T-x) (T-h) = -duo T x h := by
  unfold duo
  rw [show T-h-(T-x)=-(h-x) by ring, show T-h+(T-x)=2*T-(h+x) by ring,
    odd,reflect]
  ring

theorem at_end (T x : ℝ) : duo T x T = 2*wf T (T-x) := by
  unfold duo
  rw [show T+x=2*T-(T-x) by ring,reflect]
  ring

end Interlace

end
end HeatKernel.FirstFoot
