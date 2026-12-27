/-
The left comparison line is independent of the coefficient index.
-/
import FirstFoot.ProjectedSpeed
import FirstFoot.Stopping
import FirstFoot.AxisSigns

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n edge : ℕ} (m : Motion n edge) {T : ℝ}

theorem low_accel (ht : 0 < T) : 0 ≤ pairCenter (m.F T) (-1) 0 := by
  have hn := m.degree
  exact (m.inner_positive ht le_rfl (by omega) rfl).le

theorem low_speed (ht : 0 < T) : pairCenter (m.v T) (-1) 0 ≤ m.turn.val := by
  have hn := m.degree
  have hu := m.terminal_center (a := -1) le_rfl (by omega) 0
    (mem_reps.mpr (by omega))
  rw [show profile n m.turn.val (-1) 0 = m.turn.val by
    unfold profile; split_ifs <;> first | omega | rfl] at hu
  have hl : Tendsto (fun t => -pairCenter (m.X t) (-1) 0/t) atTop (𝓝 (-m.turn.val)) := by
    simpa only [neg_div] using hu.neg
  have h := terminal_slope ht hl
    (fun t h => (m.velocity_center (-1) 0 t h).neg)
    (fun t h => (m.accel_center (-1) 0 t h).neg)
    (fun _ h => neg_nonpos.mpr (m.low_accel h))
  exact neg_le_neg_iff.mp h

theorem low_position (ht : 0 < T) :
    pairCenter (m.X T) (-1) 0 ≤ m.turn.val*T := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _
    (fun t => pairCenter (m.v t) (-1) 0)
    ht ((m.continuous_center _ _).mono Set.Icc_subset_Ici_self)
    (fun t h => m.velocity_center _ _ t h.1)
  have h := m.low_speed hs.1
  have hz : pairCenter (m.X 0) (-1) 0 = 0 := by simp [pairCenter,m.zero]
  rwa [he,hz,sub_zero,sub_zero,div_le_iff₀ ht] at h

end Motion

end
end HeatKernel.FirstFoot
