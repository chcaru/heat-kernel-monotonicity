/-
Control of the negative part of the phase starting at the first possible sign change.
-/
import ClassicalGroups.TiltedReserve

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


theorem phase_slope (hn : 0 < n) {d : ℝ} (hd : |x| ≤ d)
    (hc : cos (x*(2*π)/n) < 0) :
    n/4 ≤ d ∧ -cos (x*(2*π)/n) ≤ 8*(d-n/4)/n := by
  let z := |x*(2*π)/n|
  have h : π/2 ≤ z := by
    by_contra! e
    obtain ⟨ha,hb⟩ := abs_lt.mp e
    exact (cos_nonneg_of_mem_Icc ⟨ha.le,hb.le⟩).not_gt hc
  have he : z ≤ d*(2*π)/n := by
    unfold z
    rw [abs_div,abs_mul,abs_of_pos (show 0 < 2*π by positivity),
      abs_of_pos (by positivity : 0 < (n:ℝ))]
    gcongr
  have hh : n/4 ≤ d := by
    have hp := h.trans he
    rw [le_div_iff₀ (by positivity)] at hp
    apply le_of_mul_le_mul_left _ pi_pos
    linarith
  have hg := (abs_le.mp (abs_cos_sub_cos_le z (π/2))).1
  rw [cos_pi_div_two,sub_zero,abs_of_nonneg (sub_nonneg.mpr h)] at hg
  have h' : cos z = cos (x*(2*π)/n) := cos_abs _
  rw [h'] at hg
  refine ⟨hh,le_trans (show -cos (x*(2*π)/n) ≤ d*(2*π)/n-π/2 by linarith) ?_⟩
  field_simp
  nlinarith [pi_lt_four]

theorem phase_toll {d : ℝ} (hn : (49:ℝ) ≤ n) (hd : n/4 ≤ d) :
    8*(d-n/4)*d ≤ 2*n*exp (d-n/4) := by
  let y := d-n/4
  have hp : 0 ≤ y := sub_nonneg.mpr hd
  have he := sum_le_exp_of_nonneg hp 3
  norm_num [sum_range_succ,Nat.factorial] at he
  have hg : 2*y ≤ exp y := by nlinarith [sq_nonneg (y-1)]
  have hh := mul_le_mul_of_nonneg_right hn (exp_pos y).le
  have hi := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) n)
  have hk : y^2 ≤ 2*exp y := by linarith
  unfold y at *
  linarith only [hi,hh,hk,exp_pos (d-n/4)]

theorem phase_draw (hn : 0 < n) (g : Counts n) (hc : cosine 1 (base n+draw g) < 0) :
    n/4 ≤ (boxes g:ℝ) ∧
    -cosine 1 (base n+draw g) ≤ 8*((boxes g:ℝ)-n/4)/n := by
  rw [cos_eq,show ∑ i, (base n+draw g) i = (Weyl.degree n:ℤ) + ∑ i, draw g i by
      simp only [Pi.add_apply,sum_add_distrib,base_total],add_sub_cancel_left] at hc ⊢
  exact phase_slope hn (draw_boxes g) hc

theorem charge_upper (g : Counts n) : charge g ≤ n*(boxes g:ℝ) := by
  rw [charge,boxes,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro k _
  rw [price,Nat.cast_mul]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (g k)) (sq_nonneg (hgt k:ℝ))]
end
end HeatKernel.FirstFoot.LateTime
