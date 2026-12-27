/-
Both sharp constants for the normalized mass deficit.
-/
import FirstFoot.SlideGain

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n p : ℕ} (m : Motion n (p+1))

theorem gain_zero :
    Tendsto (fun t => m.gain t/t) (𝓝[>] 0) (𝓝 (2*p+1:ℝ)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := m.degree; omega)
  have he : 2*p+1+2*m.turn.val-(n:ℝ)*pairCenter (m.v 0) (-1) 0 = 2*p+1 := by
    unfold pairCenter
    rw [m.initial,m.initial]
    unfold baseSpeed
    push_cast
    field_simp
    ring
  have h := ((m.ratio_zero (-1) 0).const_mul (n:ℝ)).const_sub (2*p+1+2*m.turn.val)
  rw [he] at h
  exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht
                     exact (m.norm_gain ht).symm)

theorem gain_infty :
    Tendsto (fun t => m.gain t/t) atTop (𝓝 (2*p+1-((n:ℝ)-2)*m.turn.val)) := by
  have hn := m.degree
  have hu := m.terminal_center (a := -1) le_rfl (by omega) 0
    (mem_reps.mpr (by omega))
  rw [show profile n m.turn.val (-1) 0 = m.turn.val by
    unfold profile; split_ifs <;> first | omega | rfl] at hu
  have h := (hu.const_mul (n:ℝ)).const_sub (2*p+1+2*m.turn.val)
  rw [show 2*p+1+2*m.turn.val-(n:ℝ)*m.turn.val =
      2*p+1-((n:ℝ)-2)*m.turn.val by ring] at h
  exact h.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
                     exact (m.norm_gain ht).symm)

end Motion

end
end HeatKernel.FirstFoot
