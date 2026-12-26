/-
The future impulse estimate applied to an actual zero trajectory.
-/
import FirstFoot.GapTangents

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)
include hh

theorem future_bound (ht : 0 < T) (hi : 0 ≤ i) (hi' : i ≤ h) :
    Pressure.Bound T (averageGap (m.X T) i (h+1)) (averageGap (m.v T) i (h+1))
      (largeGap (m.X T)) (largeGap (m.v T)) ((h:ℝ)+1)
      (fun t => leftSum h (m.v t)) (fun t => leftSum h (m.F t))
      (fun t => smallGap h (m.X t)) (fun t => largeGap (m.X t)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨m.avg_pos ht (by omega), (m.row T ht).spacing_pos 0,
    lt_of_lt_of_le (by positivity) (m.large_speed ht),
    fun _ hu => m.left_deriv h (ht.trans_le hu),
    fun _ hu => m.left_upper hh (ht.trans_le hu),
    fun _ hu => m.left_accel hh (ht.trans_le hu),
    fun t hu => ⟨(m.row t (ht.trans_le hu)).spacing_pos _, m.avg_tangent hh ht hu hi hi'⟩,
    fun _ hu => m.large_tangent ht hu⟩

theorem small_speed (ht : 0 < T) : 0 < smallGap h (m.v T) ∧ smallGap h (m.v T) ≤ 2/n := by
  have H := m.future_bound hh ht (i := h) (by omega) le_rfl
  rw [avg_small,avg_small] at H
  refine ⟨H.speed, ?_⟩
  rw [← m.avg_initial (i := h) (j := h+1) (by omega), avg_small, smallGap_eq, smallGap_eq]
  exact sub_le_sub
    (m.right_velocity (.inl ⟨by omega,by omega⟩) Set.self_mem_Ici ht.le ht.le)
    (m.left_velocity (by omega) (by omega) Set.self_mem_Ici ht.le ht.le)

theorem pressure_impulse (ht : 0 < T) :
    2*n*(pressure (smallGap h (m.X T))-pressure (largeGap (m.X T))) ≤
      (h:ℝ)+1-leftSum h (m.v T) := by
  have H := m.future_bound hh ht (i := h) (by omega) le_rfl
  rw [avg_small,avg_small] at H
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact H.spread hn (m.large_speed ht) (m.small_speed hh ht).2

/-- One eighth, independent of both the degree and the time. -/
theorem pressure_spread (ht : 0 < T) :
    pressure (smallGap h (m.X T))-pressure (largeGap (m.X T)) ≤ 1/8 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hn
  linarith only [m.pressure_impulse hh ht,m.left_remaining hh ht]

theorem small_rate (ht : 0 < T) :
    8/n ≤ (3+cosh (smallGap h (m.X T)))*smallGap h (m.v T) := by
  have H := m.future_bound hh ht (i := h) (by omega) le_rfl
  rw [avg_small,avg_small] at H
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact H.cosh_rate hn (m.large_speed ht) (m.left_remaining hh ht)
    (m.gap_range hh ht _).1

end Motion

end
end HeatKernel.FirstFoot
