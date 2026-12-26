/-
At an ordered contact, one unequal source makes the comparison strict.
-/
import FirstFoot.FoldForce

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Reversal

variable {n : ℕ} {T : ℝ} {X F : ℤ → ℝ} {a i j k : ℤ}

theorem strict_point (h : Reversal n X a i j) (hr : OrderedLift n T X)
    (he : pairCenter X a i = pairCenter X a j)
    (hk : pairCenter X a k ≠ pairCenter X a i) :
    pull X a i k + pull X a i (mate n X a j k) <
      pull X a j k + pull X a j (mate n X a j k) := by
  rcases hk.lt_or_gt with hv|hv
  · rw [mate,if_neg ((hv.trans_eq he).not_gt)]
    exact h.low_pair hr hv
  rw [he] at hv
  rw [mate,if_pos hv]
  exact h.high_pair hr hv

theorem strict_force (h : Reversal n X a i j) (hr : OrderedLift n T X)
    (hf : ForceLaw X F) (he : pairCenter X a i = pairCenter X a j)
    (hk : pairCenter X a k ≠ pairCenter X a i) :
    pairCenter F a i < pairCenter F a j := by
  let e := (hr.mate_involution a j).toPerm
  have hs (l : ℤ) := (hf.center a l).add (e.hasSum_iff.mpr (hf.center a l))
  have hv := hasSum_lt (i := k) (fun l => h.point hr l) (h.strict_point hr he hk) (hs i) (hs j)
  linarith only [hv]

end Reversal

end
end HeatKernel.FirstFoot
