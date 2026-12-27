/-
The outer pair controls the two boundaries of every reflected layer.
-/
import FirstFoot.LayerResult

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h i j : ℕ} {edge : ℕ} (m : Motion n edge) {T x : ℝ} {g : ℤ → ℝ} {K : ℝ → ℝ}
    (ht : 0 < T)
include ht

theorem outer_lower (hc : i+j+2 = n) (hi : i ≤ j) :
    m.X T 0+m.X T (↑(n-2:ℕ)) ≤ m.X T i+m.X T j := by
  have hr := m.folded (a := ↑n-2) (by omega) le_rfl ht
  have he := hr.ordered (i := ↑j) (j := ↑(n-2:ℕ))
    (by constructor <;> omega) (by constructor <;> omega) (by omega)
  unfold pairCenter at he
  rw [show (n:ℤ)-2-↑(n-2:ℕ)=0 by omega,show (n:ℤ)-2-j=i by omega] at he
  linarith only [he]

theorem outer_right :
    2*m.X T (↑(n-1:ℕ))-2*T ≤ m.X T 0 + m.X T (↑(n-2:ℕ)) := by
  have hn := m.degree
  have hr := m.folded (a := ↑n-2) (by omega) le_rfl ht
  have he := hr.ordered (i := ↑(n-2:ℕ)) (j := ↑(n-1:ℕ))
    (by constructor <;> omega) (by constructor <;> omega) (by omega)
  unfold pairCenter at he
  rw [show (n:ℤ)-2-↑(n-2:ℕ)=0 by omega,show (n:ℤ)-2-↑(n-1:ℕ) = -1 by omega] at he
  have hf := (m.row T ht).shift (-1)
  rw [show (-1:ℤ)+n=↑(n-1:ℕ) by omega] at hf
  linarith only [he,hf]

theorem outer_left (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (hx : x ≤ m.X T h) :
    x-m.X T 0 ≤ T := by
  have hs := m.sites ht
  have hf := hs.fold h (n-h-1) (by omega) (by omega)
  have ha := hs.le (i := h) (j := n-h-1) (by omega) (by omega)
  have hb := hs.le (i := n-1) (j := n) (by omega) le_rfl
  have hp := hs.period
  simp only [Nat.cast_zero] at hf ha hb hp
  linarith only [hf,ha,hb,hp,hx]

end Motion

end
end HeatKernel.FirstFoot
