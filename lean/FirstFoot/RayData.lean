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

theorem Splits.phase_data {n : ℕ} {c T : ℝ} {U : ℤ → ℝ} {F : ℂ → ℂ}
    (h : Splits U c F) (m : Motion n) (ht : 0 < T) (hg : Gaps (m.X T) U) :
    PhaseData (m.X T) F (lift U h.d) h.d (U 1) := by
  have hx : Tails (m.X T) := fun x => (m.row T ht).summable_odds ht x
  refine ⟨h.full_lift hg (m.row T ht),h.bottom,h.anchor hg.strict,?_,?_,?_⟩
  · simpa only [Inside,sub_self] using hg 1
  · refine combine (hg.left_cost hx h.tails (lower (m.X T))) (left_side m ht) ?_
    intro t _
    unfold lift offset
    ring
  refine combine (hg.right_cost hx h.tails (m.X T 1)) (right_side m ht) ?_
  intro t ha
  rw [show m.X T 1 - h.d = -(h.d-m.X T 1) by ring,offset_odd ha]
  unfold lift offset
  ring

end RayCount

end
end HeatKernel.FirstFoot
