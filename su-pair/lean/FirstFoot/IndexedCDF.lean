/-
Both the CDF and the reference mean move by the original number of labels.
-/
import FirstFoot.IndexedGaussian

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {m p : ℕ} {T : ℝ}

theorem IntegerLaw.cdf_shift (q : IntegerLaw) (p i : ℤ) :
    (q.shift p).cdf i = q.cdf (i-p) := by
  unfold cdf
  rw [← (Equiv.subRight p).tsum_eq (fun j : ℤ => if j ≤ i-p then q.mass j else 0)]
  refine tsum_congr fun j => ?_
  simp only [Equiv.subRight_apply,sub_le_sub_iff_right,IntegerLaw.shift]

theorem IntegerLaw.Full.shift {q : IntegerLaw} (h : q.Full) (p : ℤ) : (q.shift p).Full :=
  fun i => h (i-p)

namespace Gaussian.Data

theorem indexed_cdf (h : Data m (p+1)) (W : Trajectory (m+1)) (hw : W.flatEnd) (ht : 0 < T) :
    ∃ q : IntegerLaw, (∀ i, HasDerivAt (tailFrom m p ht h.turn.val (h.Y.X T i))
      (-q.cdf i) 0) ∧ q.Full ∧ q.mean < (p:ℝ)+1 := by
  obtain ⟨q,hq,hf,hm⟩ := h.indexed_centered W hw ht
  refine ⟨q.shift p,fun i => ?_,hf.shift p,?_⟩
  · rw [q.cdf_shift]
    simpa only [sub_add_cancel] using hq (i-p)
  · rw [IntegerLaw.mean_shift,Int.cast_natCast]
    linarith only [hm]

end Gaussian.Data

end
end HeatKernel.FirstFoot
