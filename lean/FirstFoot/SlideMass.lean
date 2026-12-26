/-
The signed interval mass at the original left boundary for any admissible split.
-/
import FirstFoot.SlideReflection

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n p : ℕ} (m : Motion n (p+1)) {T : ℝ}

def localX (T : ℝ) := slide p (m.X T)
def localV (T : ℝ) := slide p (m.v T)
def leftEnd (T : ℝ) := pairCenter (m.X T) (-1) 0

theorem local_row (ht : 0 < T) : PeriodRow n T (m.localX T) :=
  ⟨(m.row T ht).toOrderedLift.slide p,m.degree⟩

theorem left_mass (ht : 0 < T) :
    (∑ i ∈ range n, (m.leftEnd T-m.localX T (0-i)-(m.localX T i-m.leftEnd T))) ≤
      -(2*(m.turn.val+p)*T) := by
  change (∑ i ∈ range n,
    (m.leftEnd T-slide p (m.X T) (0-i)-(slide p (m.X T) i-m.leftEnd T))) ≤ _
  rw [slide_intervals (m.row T ht).toOrderedLift p,m.total_position ht]
  have hs := m.turn.scaled_index m.degree
  push_cast at hs
  have hl : m.leftEnd T ≤ m.turn.val*T := m.low_position ht
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_right hs ht.le]

end Motion

end
end HeatKernel.FirstFoot
