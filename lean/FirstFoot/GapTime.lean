/-
Gap monotonicity from position asymptotics alone.
The conclusion applies to every labeled distance.
-/
import FirstFoot.GapShift
import FirstFoot.Spacing

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

variable {n : ℕ} (m : Trajectory n)

theorem distance_mono (hn : 0 < n)
    (hl : ∀ i, ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s))
    {i j : ℤ} (hij : i ≤ j) :
    MonotoneOn (fun t => m.X t j-m.X t i) (Set.Ici 0) := by
  intro r hr t _ h
  dsimp only
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  rcases eq_or_lt_of_le (show 0 ≤ r from hr) with rfl|h₀
  · rw [m.zero,m.zero,sub_self]
    exact sub_nonneg.mpr ((m.row t h).strict.monotone hij)
  have hu := m.forward hn hl (sub_pos.mpr h) h₀ hij
  rw [add_sub_cancel] at hu
  unfold GapOrder.step at hu
  linarith only [hu]

end Trajectory

namespace Motion

variable {n : ℕ} {edge : ℕ} (m : Motion n edge)

theorem position_ratio (i : ℤ) : ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s) := by
  have hn : 0 < (n:ℤ) := by have := m.degree; omega
  have h := m.terminal (i%n) (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
  refine ⟨_,(h.add_const (((i/n:ℤ):ℝ)*2)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have he := (m.row t ht).shift_int (i%n) (i/n)
  rw [show i%(n:ℤ)+i/n*n = i by rw [Int.emod_def]; ring] at he
  rw [he]
  field_simp

theorem distance_mono {i j : ℤ} (hij : i ≤ j) :
    MonotoneOn (fun t => m.X t j-m.X t i) (Set.Ici 0) :=
  m.trajectory.distance_mono (by have := m.degree; omega) m.position_ratio hij

theorem spacing_mono (i : ℤ) : MonotoneOn (fun t => spacing (m.X t) i) (Set.Ici 0) :=
  m.distance_mono (by omega)

end Motion

end
end HeatKernel.FirstFoot
