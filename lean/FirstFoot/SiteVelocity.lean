/-
Velocity monotonicity and the terminal bound at a left site.
-/
import FirstFoot.Spacing
import FirstFoot.Stopping

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}

theorem left_velocity (hi : 0 ≤ i) (hi' : 2*i ≤ n-2) :
    MonotoneOn (fun t => m.v t i) (Set.Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => m.F t i) (convex_Ici _) (m.cont_v i) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (m.accel i t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact m.left_force ht hi hi'

theorem right_velocity (hi : ((n:ℤ)-1 ≤ 2*i ∧ i < n) ∨ i = -1) :
    AntitoneOn (fun t => m.v t i) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => m.F t i) (convex_Ici _) (m.cont_v i) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (m.accel i t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rcases hi with ⟨hi,hi'⟩|rfl
    · exact m.right_force ht hi hi'
    · have hn := m.degree
      rw [← (m.field t ht).periodic (m.row t ht) (-1)]
      exact m.right_force ht (by omega) (by omega)

theorem left_u (ht : 0 < T) (hi : 0 ≤ i) (hi' : 2*i ≤ n-2) :
    0 ≤ m.u T i := by
  rw [u, ← m.initial, sub_nonneg]
  exact m.left_velocity hi hi' Set.self_mem_Ici ht.le ht.le

theorem right_u (ht : 0 < T) (hi : ((n:ℤ)-1 ≤ 2*i ∧ i < n) ∨ i = -1) :
    m.u T i ≤ 0 := by
  rw [u, ← m.initial, sub_nonpos]
  exact m.right_velocity hi Set.self_mem_Ici ht.le ht.le

theorem left_limit (ht : 0 < T) (hi : 0 ≤ i) (hi' : 2*i ≤ n-2) :
    m.v T i ≤ 1 := by
  have hl : Tendsto (fun t => -m.X t i/t) atTop (𝓝 (-1)) := by
    simp_rw [neg_div]
    exact (m.flat i hi (by omega)).neg
  have h := terminal_slope (v := fun t => -m.v t i) (f := fun t => -m.F t i)
    ht hl (fun t h => (m.velocity i t h).neg)
    (fun t h => (m.accel i t h).neg)
    (fun t h => neg_nonpos.mpr (m.left_force h hi hi'))
  exact neg_le_neg_iff.mp h

end Motion

end
end HeatKernel.FirstFoot
