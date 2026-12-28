/-
The unique zero of the inverse-time slope in the explicit range.
-/
import ClassicalGroups.ConcaveWindow

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


theorem at_six (hn : 14 ≤ n) : 0 < slope n (6*n) := by
  have w : Range n (6*n) := ⟨hn,le_rfl⟩
  apply pos_of_mul_pos_right _ w.pos.le
  have he : ShortTime.decay n*(6*n) = 6*((n:ℝ)-1) := by
    have := w.nreal
    rw [ShortTime.decay];field_simp
  rw [scale w,score,he,ShortTime.order,dimHalf]
  nlinarith [rho_le w,(bounds w).1,w.real]

theorem at_third (w : Range n ((n:ℝ)^2/3)) : 0 < slope n ((n:ℝ)^2/3) := by
  apply pos_of_mul_pos_right _ w.pos.le
  rw [scale w,score,ShortTime.order,dimHalf]
  have h := mul_le_mul_of_nonneg_right
    (decay_bound (show 2 ≤ n by have := w.degree;omega)).2 w.pos.le
  nlinarith [rho_le w,(bounds w).1,w.real]

theorem at_square (hn : 14 ≤ n) : slope n ((n:ℝ)^2) < 0 := by
  have he : (14:ℝ) ≤ n := by exact_mod_cast hn
  have w : Range n ((n:ℝ)^2) := ⟨hn,by nlinarith⟩
  apply neg_of_mul_neg_right _ w.pos.le
  have h : ShortTime.decay n*(n:ℝ)^2 = (n:ℝ)^2-n := by
    have := w.nreal
    rw [ShortTime.decay];field_simp
  rw [scale w,score,ShortTime.order,dimHalf,h]
  nlinarith [div_nonneg (rho_nonneg w.npos) w.pos.le,(bounds w).2.1]

structure Turn (n : ℕ) (T : ℝ) : Prop extends Range n T where
  strict : 6*n < T
  lower : (n:ℝ)^2/3 < T
  upper : T < (n:ℝ)^2
  critical : slope n T = 0

theorem turn (hn : 14 ≤ n) : ∃ T, Turn n T := by
  have he : (14:ℝ) ≤ n := by exact_mod_cast hn
  have hc : ContinuousOn (slope n) (Set.Icc (6*n) ((n:ℝ)^2)) := fun T h =>
    (slope_deriv (show Range n T from ⟨hn,h.1⟩)).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨T,⟨hl,hu⟩,hz⟩ := intermediate_value_Ioo' (by nlinarith : 6*n ≤ (n:ℝ)^2) hc
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨at_square hn,at_six hn⟩)
  refine ⟨T,⟨⟨hn,hl.le⟩,hl,?_,hu,hz⟩⟩
  by_contra! h
  have hw := hl.le.trans h
  have hh := (anti hn).antitoneOn (show T ∈ Set.Ici _ from hl.le) hw h
  linarith [at_third ⟨hn,hw⟩]

theorem time_bound (h : Turn n T) : π^2/T < 3*π^2/(n:ℝ)^2 := by
  have hp := h.nreal
  rw [div_lt_div_iff₀ h.pos (by positivity)]
  linarith [mul_lt_mul_of_pos_left h.lower (by positivity : 0 < π^2)]
end
end HeatKernel.FirstFoot.EarlyPeak
