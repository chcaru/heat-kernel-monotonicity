/-
Comparison of the lower reflected centers with the center of a marked gap.
-/
import FirstFoot.FlatCover

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n edge : ℕ} (m : Motion n edge) {T : ℝ}

theorem flat_le (A : Trajectory n) (ha : A.flatEnd) (ht : 0 < T) (i : ℤ) :
    A.X T i ≤ m.X T i := by
  refine A.position_le m.trajectory ?_ ht i
  intro k hk
  obtain ⟨h₀,h₁⟩ := mem_Ico.mp hk
  refine ⟨1,_,ha k h₀ h₁,m.terminal k h₀ h₁,?_⟩
  split <;> linarith only [m.turn.pos]

theorem lower_cover {d : ℕ} (M : Motion (d+1) edge)
    (A : Trajectory d) (B : Trajectory (d+1)) (ha : A.flatEnd) (hb : B.flatEnd)
    (ht : 0 < T) (k : ℤ) :
    pairCenter (A.X T) (2*edge-3) k < pairCenter (M.X T) (2*edge-1) edge := by
  have hi := M.turn.index_pos M.degree
  have hu := M.turn.index
  have he := Interlace.cover A B ha hb (l := edge-1) (by omega) (by omega) ht k
  rw [show 2*((edge:ℤ)-1)-1=2*edge-3 by ring,
    show 2*((edge:ℤ)-1)+1=2*edge-1 by ring, sub_add_cancel] at he
  exact he.trans_le (div_le_div_of_nonneg_right
    (add_le_add (M.flat_le B hb ht _) (M.flat_le B hb ht _)) (by norm_num))

end Motion

end
end HeatKernel.FirstFoot
