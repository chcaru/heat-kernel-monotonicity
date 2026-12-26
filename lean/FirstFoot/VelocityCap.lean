/-
The velocity contribution to the residual, controlled in two different ways.
-/
import FirstFoot.MinimumGap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}

theorem average_increment {j : ℤ} (hij : i < j) :
    ((j:ℝ)-i)*(1-n*averageGap (m.v T) i j/2) =
    n*m.u T i/2 - n*m.u T j/2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := m.degree; omega)
  have h₀ : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  unfold averageGap u baseSpeed
  field_simp
  ring

theorem velocity_terminal (ht : 0 < T) (hi : 0 ≤ i) (hi' : 2*i ≤ n-2) :
    n*m.u T i/2 ≤ ((n:ℝ)-1)/2-i-m.turn.val := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := m.degree; omega)
  have he : n*m.u T i/2 = n*m.v T i/2 - (2*i+1+2*m.turn.val)/2 := by
    unfold u baseSpeed
    field_simp
  linarith only [he, mul_le_mul_of_nonneg_left (m.left_limit ht hi hi') hn.le]

variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)
include hh

theorem velocity_cap (ht : 0 < T) (hi' : i ≤ h) :
    n*m.u T i/2 ≤ ((h:ℝ)+1-i)*
      (1-n*averageGap (m.v T) i (h+1)/2) := by
  have he := m.average_increment (T := T) (i := i) (j := h+1) (by omega)
  push_cast at he
  rw [he]
  have hr := m.right_u ht (i := h+1) (.inl ⟨by omega,by omega⟩)
  linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hr]

theorem velocity_scaled (ht : 0 < T) (hi : 0 ≤ i) (hi' : i ≤ h) :
    n*m.u T i/2 ≤ ((h:ℝ)+1-i)*min 1 (1/(8*pressure (smallGap h (m.X T)))) := by
  have hh₀ : 0 < (h:ℝ)+1-i := by
    have he : (i:ℝ) ≤ h := by exact_mod_cast hi'
    linarith
  have hr := (m.future_bound hh ht hi hi').speed
  have hp : 0 < pressure (smallGap h (m.X T)) := Pressure.pos ((m.row T ht).spacing_pos (h+1))
  apply (m.velocity_cap hh ht hi').trans
  apply mul_le_mul_of_nonneg_left _ hh₀.le
  refine le_min (sub_le_self _ (by positivity)) ?_
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 8) hp),mul_comm]
  exact m.span_rate hh ht hi hi'

end Motion

end
end HeatKernel.FirstFoot
