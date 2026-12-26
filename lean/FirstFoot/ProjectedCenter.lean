/-
The innermost reflected center has strictly positive acceleration.
-/
import FirstFoot.AxisStrict

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n edge : ℕ} (m : Motion n edge) {T : ℝ}

def axis (e : ℕ) : ℤ := 2*e-1
def outside (n e : ℕ) : ℤ := (axis e+n)/2

include m in
theorem index_limits : 0 < edge ∧ 2*edge+2 ≤ n :=
  ⟨m.turn.index_pos m.degree,m.turn.index⟩

theorem edge_range (ht : 0 < T) :
    CenterRange (m.X T) (axis edge) edge (outside n edge) := by
  obtain ⟨hi,hu⟩ := m.index_limits
  exact (m.folded (a := axis edge) (by unfold axis;omega)
    (by unfold axis;omega) ht).range (m.row T ht).toOrderedLift (by omega)
      (by unfold axis;omega) rfl

theorem edge_spread (ht : 0 < T) : 0 < centerSpan (m.X T) (axis edge) edge (outside n edge) := by
  obtain ⟨hi,hu⟩ := m.index_limits
  exact m.fold_span ht (by unfold axis; omega) (by unfold axis; omega)
    (by unfold axis; omega) rfl

theorem edge_accel (ht : 0 < T) : 0 < pairCenter (m.F T) (axis edge) edge :=
  (m.edge_range ht).strict (m.row T ht) (m.law T ht) (m.edge_spread ht)

end Motion

end
end HeatKernel.FirstFoot
