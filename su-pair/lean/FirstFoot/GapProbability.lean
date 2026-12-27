/-
The instantaneous spacing rates form a strictly positive probability distribution.
-/
import FirstFoot.VelocityStrict

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

variable {n : ℕ} (m : Trajectory n) {T : ℝ}

def gapRate (T : ℝ) (i : ℤ) := (m.v T (i+1)-m.v T i)/2

theorem shift_velocity (ht : 0 < T) (i : ℤ) :
    m.v T (i+n) = m.v T i+2 := by
  have h := (m.velocity i T ht).fun_add ((hasDerivAt_id' T).const_mul 2)
  rw [mul_one] at h
  refine (m.velocity (i+n) T ht).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds ht] with t h
  exact (m.row t h).shift i

theorem gap_rate_sum (ht : 0 < T) :
    ∑ i ∈ range n, m.gapRate T i = 1 := by
  have he := sum_range_sub (fun i => m.v T i) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at he
  have hv := m.shift_velocity ht 0
  rw [zero_add] at hv
  rw [hv] at he
  simp only [gapRate,div_eq_mul_inv,← sum_mul,he]
  ring

theorem gap_rate_prob (hn : 0 < n)
    (hl : ∀ i, ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s)) (ht : 0 < T) :
    (∀ i, 0 < m.gapRate T i) ∧ ∑ i ∈ range n, m.gapRate T i = 1 :=
  ⟨fun _ => half_pos (sub_pos.mpr (m.velocity_strict hn hl ht (by omega))),
    m.gap_rate_sum ht⟩

theorem gap_rate_lt_one (hn : 2 ≤ n)
    (hl : ∀ i, ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s)) (ht : 0 < T) (i : ℤ) :
    m.gapRate T i < 1 := by
  have h := m.velocity_strict (by omega : 0 < n) hl ht (by omega : i+1 < i+n)
  rw [m.shift_velocity ht] at h
  unfold gapRate
  linarith only [h]

end Trajectory

theorem Motion.velocity_strict {n : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} (ht : 0 < T) :
    StrictMono (m.v T) :=
  m.trajectory.velocity_strict (by have := m.degree;omega) m.position_ratio ht

end
end HeatKernel.FirstFoot
