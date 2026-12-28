/-
Recovering the actual first central Fourier mode by the conditional Gaussian normalization.
-/
import ClassicalGroups.ThetaRatio

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open Transitions (Label)

def rewardTerm (t : ℝ) (p : Label n) :=
  classScale n t 0*H 1 (n*t) 0*(tilted 1 t p.val*cos (speed 1*offset p.val))

def adjusted (t : ℝ) (m : Config n) :=
  tiltedC t m*thetaAdjust (n*t) (S 0 m/n)

theorem reward_sum (hn : 0 < n) (ht : 0 < t) (p : Label n) :
    HasSum (fun j : ℤ => adjusted t (unpack (p,j))) (rewardTerm t p) := by
  let u := offset p.val
  let c := classScale n t 0*tilted 1 t p.val * thetaAdjust (n*t) u
  have hs := (theta (show 0 < n*t by positivity) u).mul_left c
  convert hs using 1 <;> try rfl
  · ext j
    rw [adjusted,tiltedC,class_S hn,zero_add,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0),
      theta_period (by positivity),class_law hn,zero_add]
    have he : Weyl.casimir (unpack (p,j)) = Weyl.casimir p.val :=
      Transitions.energy_shift hn p.val j
    rw [he]
    unfold c u tilted;ring
  unfold rewardTerm c thetaAdjust u
  simp only [speed,Int.cast_one,mul_one]
  have := H_pos 1 (show 0 < n*t by positivity) (offset p.val)
  field_simp

def lowerTerm (t : ℝ) (m : Config n) :=
  tiltedC t m - 9*exp (n*t/4)/(n:ℝ)^2*(tiltedC t m*S 0 m^2)

theorem signal_lower (hn : 2 ≤ n) (ht : 0 < t) (hb : 13.5 ≤ n*t) :
    C n t - 9*exp (n*t/4)/(n:ℝ)^2*mixed n t ≤
      classScale n t 0*H 1 (n*t) 0*amplitude n 1 t 1 := by
  have h : 0 < n := by omega
  have hs := (C_sum h ht).sub ((mixed_sum hn ht).mul_left (9*exp (n*t/4)/(n:ℝ)^2))
  have he := (Equiv.hasSum_iff (Equiv.ofBijective _ (cells h))).mpr hs
  apply hasSum_le _ (class_sum h hs)
    ((amplitude_sum h ht 1 1).mul_left (classScale n t 0*H 1 (n*t) 0))
  intro p
  refine hasSum_le ?_ (he.summable.prod_factor p).hasSum (reward_sum h ht p)
  intro j
  let m := unpack (p,j)
  change lowerTerm t m ≤ adjusted t m
  unfold adjusted
  apply le_trans _ (mul_le_mul_of_nonneg_left (theta_minoration hb _) (tilted_nonneg hn ht m))
  unfold lowerTerm
  exact le_of_eq (by ring)

theorem signal_test (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t) (hb : 13.5 ≤ n*t)
    (h : 9*exp (n*t/4)*expense n t < 2*(n*t)*C n t) :
    deriv (ShortTime.F b) t < 0 := by
  have hp := Fin.pos b
  have he : 0 < C n t - 9*exp (n*t/4)/(n:ℝ)^2*mixed n t := by
    rw [expense_eq] at h
    field_simp at h ⊢
    linarith only [h]
  have hh := he.trans_le (signal_lower hn ht hb)
  have hg := pos_of_mul_pos_right hh (mul_pos (scale_pos _ ht _) (H_pos 1
    (show 0 < n*t by positivity) _)).le
  rw [amplitude,spectrum_one b ht,Complex.neg_re,Complex.ofReal_re] at hg
  exact neg_pos.mp hg
end
end HeatKernel.FirstFoot.Ensemble
