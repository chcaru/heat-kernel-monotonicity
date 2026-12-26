/-
Exact mass deficit and the strict dependence of its normalized value on time.
-/
import FirstFoot.AxisLimits
import FirstFoot.SlideFold

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n p : ℕ} (m : Motion n (p+1)) {T : ℝ}

def gain (t : ℝ) := (2*p+1+2*m.turn.val)*t - n*m.leftEnd t

theorem norm_gain (ht : 0 < T) :
    m.gain T/T = 2*p+1+2*m.turn.val - n*(m.leftEnd T/T) := by
  rw [gain,sub_div,mul_div_cancel_right₀ _ ht.ne',mul_div_assoc]

theorem strict_gain :
    StrictAntiOn (fun t => m.gain t/t) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hn := m.degree
  dsimp only
  rw [m.norm_gain hs,m.norm_gain ht]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (m.inner_ratio (a := -1) (i := 0) le_rfl (by omega) rfl hs ht hst)
    (Nat.cast_pos.mpr (by omega))) _

theorem gain_floor (ht : 0 < T) :
    (2*p+1-((n:ℝ)-2)*m.turn.val)*T < m.gain T := by
  have hu := m.strict_gain (show T ∈ Set.Ioi (0:ℝ) from ht)
    (show T+1 ∈ Set.Ioi (0:ℝ) from by show 0 < T+1; linarith) (by linarith)
  refine (lt_div_iff₀ ht).mp (lt_of_le_of_lt ?_ hu)
  rw [le_div_iff₀ (by linarith : 0 < T+1),gain]
  have hl : m.leftEnd (T+1) ≤ m.turn.val*(T+1) := m.low_position (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem gain_lower (ht : 0 < T) : (m.turn.val+p)*T < m.gain T := by
  have hh := m.turn.scaled_index m.degree
  push_cast at hh
  exact (mul_le_mul_of_nonneg_right (by linarith only [hh]) ht.le).trans_lt (m.gain_floor ht)

theorem gain_pos (ht : 0 < T) : 0 < m.gain T :=
  (mul_pos (add_pos_of_pos_of_nonneg m.turn.pos (Nat.cast_nonneg p)) ht).trans
    (m.gain_lower ht)

end Motion

end
end HeatKernel.FirstFoot
