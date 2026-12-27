/-
The speed and position comparisons for a general inner edge and the whole segment.
-/
import FirstFoot.ProjectedCenter

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n edge : ℕ} (m : Motion n edge) {T : ℝ}

theorem edge_initial :
    2*m.turn.val ≤ pairCenter (m.v 0) (axis edge) edge := by
  have hn : (4:ℝ) ≤ n := by exact_mod_cast m.degree
  have hn0 : (0:ℝ) < n := by linarith
  unfold pairCenter axis
  rw [m.initial,m.initial]
  unfold baseSpeed
  push_cast
  field_simp
  linarith only [m.turn.scaled_index m.degree]

theorem edge_speed (ht : 0 < T) :
    2*m.turn.val < pairCenter (m.v T) (axis edge) edge := by
  have hc : ContinuousOn (fun t => pairCenter (m.v t) (axis edge) edge) (Set.Icc 0 T) :=
    (((m.cont_v edge).add (m.cont_v (axis edge-edge))).div_const _).mono Set.Icc_subset_Ici_self
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _
    (fun t => pairCenter (m.F t) (axis edge) edge)
    ht hc (fun t h => m.accel_center _ _ t h.1)
  have h := m.edge_accel hs.1
  rw [he,sub_zero,lt_div_iff₀ ht,zero_mul,sub_pos] at h
  exact m.edge_initial.trans_lt h

theorem edge_position (ht : 0 < T) :
    2*m.turn.val*T < pairCenter (m.X T) (axis edge) edge := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _
    (fun t => pairCenter (m.v t) (axis edge) edge)
    ht ((m.continuous_center _ _).mono Set.Icc_subset_Ici_self)
    (fun t h => m.velocity_center _ _ t h.1)
  have h := m.edge_speed hs.1
  have hz : pairCenter (m.X 0) (axis edge) edge = 0 := by simp [pairCenter,m.zero]
  rwa [he,hz,sub_zero,sub_zero,lt_div_iff₀ ht] at h

end Motion

end
end HeatKernel.FirstFoot
