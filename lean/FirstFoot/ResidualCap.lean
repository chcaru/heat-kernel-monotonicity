/-
Combine the velocity and regular parts of the residual.
-/
import FirstFoot.RegularGap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h i : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {g : ℤ → ℝ}
    (ht : 0 < T) (hg : Field signedBose (m.X T) (correction g))

include ht hg in
theorem residual_nonneg (hi : 2*i ≤ n-2) :
    0 ≤ m.residual T g i := by
  have hn := m.degree
  exact add_nonneg (div_nonneg (m.left_u ht (by omega) (by omega)) (by norm_num))
    (div_nonneg ((m.left_site ht (by omega) (by omega)).nonneg boseInteraction
      (m.row T ht).strict hg) (Nat.cast_nonneg _))

theorem residual_scaled (i : ℕ) :
    n*m.residual T g i = n*m.u T i/2 + correction g i := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := m.degree; omega)
  rw [residual,mul_add, mul_div_cancel₀ _ hn,mul_div_assoc]

variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)

include ht hg hh

theorem residual_terminal (hi : i ≤ h) :
    n*m.residual T g i ≤ 1/8 + (((n:ℝ)-1)/2-i-m.turn.val) := by
  have hv := m.velocity_terminal ht (i := i) (by omega) (by omega)
  push_cast at hv
  rw [m.residual_scaled]
  linarith only [hv,(abs_le.mp (m.correction_eighth hh ht hg i)).2]

theorem residual_pressure (hi : i ≤ h) {G : ℝ} (hG : smallGap h (m.X T) ≤ G) :
    n*m.residual T g i ≤ 1/8 +
      ((h:ℝ)+1-i)*min 1 (1/(8*pressure G)) := by
  have hs : 0 < smallGap h (m.X T) := (m.row T ht).spacing_pos _
  have hp := Pressure.pos (hs.trans_le hG)
  have hu := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
    (mul_pos (by norm_num : (0:ℝ) < 8) hp)
    (mul_le_mul_of_nonneg_left (Pressure.anti hs (hs.trans_le hG) hG) (by norm_num))
  have hv := m.velocity_scaled hh ht (i := i) (by omega) (by omega)
  push_cast at hv
  have hc : 0 ≤ (h:ℝ)+1-i := by
    have hi' : (i:ℝ) ≤ h := by exact_mod_cast hi
    linarith
  have ht' := hv.trans (mul_le_mul_of_nonneg_left (min_le_min_left 1 hu) hc)
  rw [m.residual_scaled]
  linarith only [ht',(abs_le.mp (m.correction_eighth hh ht hg i)).2]

theorem first_even (he : n = 2*h+2) :
    n*m.residual T g (h-1) ≤ 13/8 := by
  have hd := m.degree
  have h₀ : 1 ≤ h := by omega
  have hn : (n:ℝ) = 2*h+2 := by exact_mod_cast he
  have hv := m.residual_terminal ht hg hh (i := h-1) (by omega)
  rw [Nat.cast_sub h₀, Nat.cast_one] at hv
  linarith only [hn,hv,m.turn.pos]

end Motion

end
end HeatKernel.FirstFoot
