/-
Local estimates for comparison of the seven neighboring determinants.
-/
import ClassicalGroups.PairedTails

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def factor (n : ℕ) (t : ℝ) := ratio n t * ratio (n-1) t * ratio (n+1) t

structure Bounds (n : ℕ) (t A q C D : ℝ) : Prop where
  speed : rate n t ≤ A
  kernel : exp (-rate n t) ≤ q
  small : q ≤ 0.6
  loss : 4*A*band q ≤ D
  excess : 2*A-1 ≤ C
  odd : 80*A*q^9*(1+A/2) ≤ (C-(2*A-1))*(1-A/2)
  positive : 0 ≤ C

variable {A q U D : ℝ} (hn : 0 < n) (ht : 0 < t) (H : Bounds n t A q U D)
include hn ht H

omit hn ht in
theorem Bounds.loss_bound : 4*rate n t*band q ≤ D := by
  have := (exp_pos _).le.trans H.kernel
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left H.speed (by norm_num)) (by unfold band;positivity)) H.loss

theorem Bounds.odd_bound :
    2*rate n t*gap n t+80*rate n t*q^9 ≤ (1+U)*gap n t := by
  have hg := gap_lower hn ht
  have hy := (gap_range hn ht).1
  have hp := rate_pos hn ht
  have ha := H.speed
  have ha' := hp.trans_le ha
  have hq := (exp_pos _).trans_le H.kernel
  have hh : 1-A/2 ≤ (1+A/2)*gap n t := by nlinarith
  have he : 80*rate n t*q^9 ≤ (U-(2*A-1))*gap n t := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+A/2 by positivity)
    apply le_trans _ (le_trans H.odd _)
    · gcongr
    rw [mul_assoc,mul_comm (gap n t)]
    exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr H.excess)
  nlinarith

theorem Bounds.ordinary :
    1-D-(A-D/2)*gap n t ≤ fraction n t := by
  have hg := gap_range hn ht
  have he := near_ordinary ⟨0,hn⟩ ht H.kernel H.small
  have hh := mul_le_mul_of_nonneg_right (Bounds.loss_bound H)
    (show 0 ≤ 1-gap n t/2 by linarith [hg.2])
  linarith only [he,hh,mul_le_mul_of_nonneg_right H.speed hg.1.le]

theorem Bounds.opposite :
    rate n t*gap n t-D ≤ ratio n t*(Ensemble.opposite n t-1) := by
  apply le_trans _ (near_opposite ⟨0,hn⟩ ht H.kernel H.small)
  have := (exp_pos _).trans_le H.kernel
  have := rate_pos hn ht
  exact sub_le_sub_left ((mul_le_of_le_one_right (by unfold band;positivity)
    (by linarith [(gap_range hn ht).1])).trans (Bounds.loss_bound H)) _

theorem Bounds.joint :
    fraction n t ≤ factor n t*(fraction n t+U*gap n t) := by
  have he := near_joint ⟨0,hn⟩ ht H.kernel H.small
  have hh := Bounds.odd_bound hn ht H
  have hr : ratio n t*Ensemble.opposite n t ≤ fraction n t+U*gap n t := by
    unfold gap at *
    linarith only [he,hh]
  have hp : 0 < factor n t := by
    unfold factor; exact mul_pos (mul_pos (ratio_pos _ ht) (ratio_pos _ ht)) (ratio_pos _ ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hp.le)
  rw [ratio_identity hn ht,factor];exact le_of_eq (by ring)
end
end HeatKernel.FirstFoot.Ensemble
