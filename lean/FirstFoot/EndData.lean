/-
Only the three ordered product representations remain as input to the mean theorem.
-/
import FirstFoot.EndTerminal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {m : ℕ}

theorem foot_range (hm : 3 ≤ m) : 0 < foot (m+1) ∧ foot (m+1) < 1 := by
  have he : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  rw [foot,Nat.cast_succ,add_sub_cancel_right]
  exact ⟨one_div_pos.mpr (by linarith),(div_lt_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)⟩

def data {edge : ℕ} (hm : 3 ≤ m) (D : EdgeTurn (m+1) edge) {Y : Jets.Path m} {X : Jets.Path (m+1)} {Z : Jets.Path (m+2)}
    (hy : Product Y m 0 (m+1) D.val)
    (hx : Product X m 1 m D.val)
    (hz : Product Z m 2 (m+1) D.val) : Gaussian.Data m edge where
  degree := hm
  turn := D
  Y := Y
  X := X
  Z := Z
  H := hy
  A := hx
  V := hz
  flat := flat (by omega) hy
  terminal := terminal hx D.pos (by linarith only [D.half (by omega)])

end Terminal

end
end HeatKernel.FirstFoot
