/-
The phase lift, boundary conditions, and both side inequalities from interlacing.
-/
import FirstFoot.RayBound
import FirstFoot.RayProduct
import FirstFoot.RayRight

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

theorem left_end {n p : ℕ} {T : ℝ} (m : Motion n (p+1)) (ht : 0 < T) :
    m.leftEnd T < m.localX T 0 := by
  have h := (m.row T ht).strict
  have hl := h (show -1 < (0:ℤ) by decide)
  have hu := h.monotone (show (0:ℤ) ≤ 0+p by omega)
  unfold Motion.leftEnd Motion.localX slide pairCenter
  rw [sub_zero]
  linarith only [hl,hu]

theorem Splits.indexed_data {n p : ℕ} {c T : ℝ} {U : ℤ → ℝ} {F : ℂ → ℂ}
    (h : Splits U c F) (m : Motion n (p+1)) (ht : 0 < T) (hg : Gaps (m.localX T) U) :
    PhaseData (m.localX T) F (lift U h.d) h.d (U 1) (m.leftEnd T) := by
  have hx : Tails (m.localX T) := fun x => (m.local_row ht).summable_odds ht x
  refine ⟨h.full_lift hg (m.local_row ht),h.bottom,h.anchor hg.strict,?_,?_,?_⟩
  · simpa only [Inside,sub_self] using hg 1
  · refine combine (hg.left_cost hx h.tails (m.leftEnd T)) (left_side m ht) ?_
    intro t _
    unfold lift offset
    ring
  refine combine (hg.right_cost hx h.tails (m.localX T 1)) (right_side m ht) ?_
  intro t ha
  rw [show m.localX T 1 - h.d = -(h.d-m.localX T 1) by ring,offset_odd ha]
  unfold lift offset
  ring

theorem Splits.phase_data {n : ℕ} {c T : ℝ} {U : ℤ → ℝ} {F : ℂ → ℂ}
    (h : Splits U c F) (m : Motion n) (ht : 0 < T) (hg : Gaps (m.X T) U) :
    PhaseData (m.X T) F (lift U h.d) h.d (U 1) := by
  have he : m.localX T = m.X T := by funext i; simp [Motion.localX,slide]
  have hl : m.leftEnd T = lower (m.X T) := by simp [Motion.leftEnd,pairCenter,lower,add_comm]
  rw [← hl,← he]
  exact h.indexed_data (p := 0) m ht (by rw [he]; exact hg)

end RayCount

end
end HeatKernel.FirstFoot
