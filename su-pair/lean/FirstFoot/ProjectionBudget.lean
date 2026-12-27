/-
The budget for a layer of a zero trajectory, using the actual
logarithmic field and any gap G at least as large as the minimum gap.
-/
import FirstFoot.ResidualCap
import FirstFoot.BlockBudget

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace BlockCost

def factor (n h s : ℕ) : ℝ := if s = 1 ∧ n = 2*h+2 then 3 else 2

def charge (ν z : ℝ) := 4*√(ν*z/(1+2*z))

theorem factor_pos (n h s : ℕ) : 0 < factor n h s := by
  unfold factor
  split <;> norm_num

theorem charge_nonneg (ν z : ℝ) : 0 ≤ charge ν z := by
  unfold charge
  positivity

theorem charge_sq {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    (charge ν z)^2*(1+2*z) = 16*ν*z := by
  rw [charge,mul_pow,sq_sqrt (by positivity)]
  field_simp
  ring

variable {n h s : ℕ} {edge : ℕ} (m : Motion n edge) {T G : ℝ} {g : ℤ → ℝ}
    (ht : 0 < T) (hg : Field signedBose (m.X T) (correction g))
    (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (hs : 1 ≤ s) (hs' : s ≤ h)
    (hG : smallGap h (m.X T) ≤ G)

include ht hg hh hs hs' hG

theorem trajectory :
    Budget (exp (-G)) (min 1 (1/(8*pressure G)))
      (charge (factor n h s) (exp (-G))) (s-1) (h-s)
      (fun i => n*m.residual T g (h-s-i)) := by
  have h₀ : 0 < G := lt_of_lt_of_le ((m.row T ht).spacing_pos _) hG
  have hz := exp_pos (-G)
  have hu := exp_lt_one_iff.mpr (neg_neg_of_pos h₀)
  have hp := Pressure.pos h₀
  refine ⟨hz, hu, charge_nonneg _ _, le_min (by norm_num) (by positivity), min_le_left _ _,
    ?_, ?_, ?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [Pressure.exp_form h₀]
    have hv := sub_pos.mpr hu
    exact le_of_eq (by field_simp)
  · intro i hi
    have hr := m.residual_pressure ht hg hh (i := h-s-i) (by omega) hG
    rw [Nat.cast_sub hi,Nat.cast_sub hs'] at hr
    rw [Nat.cast_sub hs,Nat.cast_one]
    linarith only [hr]
  · rw [charge_sq (factor_pos _ _ _) hz]
    unfold factor
    split_ifs with he
    · refine Or.inr ⟨by omega,?_,by linarith⟩
      rw [he.1,Nat.sub_zero]
      exact m.first_even ht hg hh he.2
    · exact Or.inl (by linarith)

end BlockCost

end
end HeatKernel.FirstFoot
