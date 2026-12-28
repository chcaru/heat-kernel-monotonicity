/-
Local strict test at one site of an asymmetric comparison profile.
-/
import ClassicalGroups.OddHarmonics

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {A a q D U : ℝ}

structure Sharp (n : ℕ) (t A a q D U : ℝ) : Prop where
  hi : rate n t ≤ A
  lo : a ≤ rate n t
  pos : 0 ≤ a
  kernel : exp (-rate n t) ≤ q
  small : q ≤ 0.6
  loss : 4*A*(4*q^4+10*q^9) ≤ D
  odd : relativeCost A q ≤ U
  positive : 0 ≤ U

variable (hn : 0 < n) (ht : 0 < t) (H : Sharp n t A a q D U)

include H in
theorem Sharp.loss_bound : 4*rate n t*band q ≤ D := by
  have := (exp_pos _).le.trans H.kernel
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left H.hi (by norm_num)) (by unfold band;positivity)) H.loss

include hn ht H

theorem Sharp.ordinary :
    1-D-(A-D/2)*gap n t ≤ fraction n t := by
  have hg := gap_range hn ht
  have he := near_ordinary ⟨0,hn⟩ ht H.kernel H.small
  have hh := mul_le_mul_of_nonneg_right (Sharp.loss_bound H)
    (show 0 ≤ 1-gap n t/2 by linarith [hg.2])
  linarith only [he,hh,mul_le_mul_of_nonneg_right H.hi hg.1.le]

theorem Sharp.joint : fraction n t ≤ factor n t*(fraction n t+U*gap n t) := by
  have hp : 0 ≤ factor n t := (mul_pos (mul_pos (ratio_pos _ ht)
    (ratio_pos _ ht)) (ratio_pos _ ht)).le
  exact (relative_factor hn ht H.hi H.kernel H.small).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right H.odd (gap_range hn ht).1.le) _) hp)

theorem Sharp.compares {k x l r : ℝ}
    (hx : x < 1) (hk : 0 ≤ k) (hk' : k*x ≤ 1)
    (hl : 2*k*x ≤ l+r) (h : Positive (1-D) (A-D/2) k U x) :
    Compares n t x l r := by
  intro z hz hz' hy ha hb
  have hp := (gap_range hn ht).1
  have hh : gap n t ≤ x := by
    rw [hy] at hp ⊢
    exact mul_le_of_le_one_left (pos_of_mul_pos_right hp hz.le).le hz'
  apply cubic_forbidden h hp hh hx hk hk' (fraction_pos hn ht) H.positive _
    (Sharp.ordinary hn ht H) (Sharp.joint hn ht H)
  have hg : ratio (n-1) t+ratio (n+1) t ≤ 2*(1-k*gap n t) := by
    rw [hy];unfold gap at ha hb; linarith only [ha,hb,mul_le_mul_of_nonneg_left hl hz.le]
  have h1 := add_pos (ratio_pos (n-1) ht) (ratio_pos (n+1) ht)
  have h2 := pow_le_pow_left₀ h1.le hg 2
  rw [factor,show 1-gap n t = ratio n t by unfold gap;ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos n ht).le
  linarith only [h2,sq_nonneg (ratio (n-1) t-ratio (n+1) t)]


theorem Sharp.previous {y v : ℝ} (hy : y ≤ gap n t) (hy' : 0 ≤ y)
    (hv : 0 ≤ v) (h : v ≤ a*y ∨ (1-y)*v ≤ a*y - D*(1-y/2)) :
    v ≤ opposite n t-1 := by
  have he := mul_le_mul H.lo hy hy' (rate_pos hn ht).le
  rcases h with h|h
  · linarith only [h,he,secant_down hn ht,opposite_ge hn ht]
  have hh := near_opposite ⟨0,hn⟩ ht H.kernel H.small
  have hp := (exp_pos _).le.trans H.kernel
  have hl : 4*rate n t*band q*(1-gap n t/2) ≤ D*(1-y/2) :=
    mul_le_mul (Sharp.loss_bound H) (by linarith) (by linarith [(gap_range hn ht).2])
      (le_trans (by have := rate_pos hn ht;unfold band;positivity) (Sharp.loss_bound H))
  apply le_of_mul_le_mul_left _ (ratio_pos n ht)
  have h' := mul_le_mul_of_nonneg_right hy hv
  unfold gap at *
  linarith only [he,h',hh,hl,h]
end
end HeatKernel.FirstFoot.Ensemble
