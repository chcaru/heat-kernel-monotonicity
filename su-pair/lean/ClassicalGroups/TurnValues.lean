/-
Match the dimensionless ratios with the actual derivatives along the edge.
-/
import ClassicalGroups.JetMargins

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}


variable (h : Turn (m+1) T)
include h

theorem scale_core : K m T 0 * EdgeJets.weight m T = core m T (m+1) := by
  have he := exact_profile h 1
  have ha : adjust m 1 = 1 := by
    rw [adjust,pow_one,Nat.factorial_succ,Nat.cast_mul,mul_comm,div_self (by positivity)]
  rw [ha,Nat.factorial_one,Nat.cast_one,pow_one,pow_one,prof_first h] at he
  have hp := speed_pos m h.pos
  field_simp at he
  linarith

theorem profile_A (q : ℕ) :
    J q (EdgeJets.profile m T) = (-1:ℝ)^q * A m T q * K m T 0 * speed m T^q := by
  have ht := speed_pos m h.pos
  have hy := weight_pos m h.pos
  have hx := K_pos m h.pos
  rw [A,← scale_core h]
  have he := exact_profile h q
  field_simp at he ⊢
  linarith

theorem A_second : d2 m T = (A m T 2 - 1) * speed m T^2 := by
  have he := profile_A h 2
  rw [prof_second h] at he
  apply mul_left_cancel₀ (K_pos m h.pos).ne'
  linarith

theorem A_third :
    J 3 (K m T) = (-A m T 3 + 3*A m T 2 - 2) * (K m T 0 * speed m T^3) := by
  have he := profile_A h 3
  rw [prof_third h,(damp_terms m T).2.1,A_second h] at he
  linarith

theorem A_fourth :
    (A m T 4 - 4*A m T 3 - 3*(A m T 2)^2 + 12*A m T 2 - 6) *
      (K m T 0 * speed m T^4) ≤ J 4 (K m T) := by
  have he := profile_A h 4
  rw [prof_fourth h,(damp_terms m T).2.2,A_third h,A_second h] at he
  have hh := mul_le_mul_of_nonneg_left (d4_le m T) (K_pos m h.pos).le
  rw [A_second h] at hh
  linarith only [hh,he]

theorem cubic_quartic : J 3 (K m T) < 0 ∧ 0 < J 4 (K m T) := by
  obtain ⟨hc,hq⟩ := margins h.toRange
  have hx := K_pos m h.pos
  have hv := speed_pos m h.pos
  rw [A_third h]
  exact ⟨mul_neg_of_neg_of_pos hc (by positivity),
    (mul_pos hq (by positivity)).trans_le (A_fourth h)⟩
end
end HeatKernel.FirstFoot.EarlyPeak
