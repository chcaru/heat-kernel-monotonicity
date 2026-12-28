/-
Two usable lower bounds for the normalized covariance if the sign were to fail.
-/
import ClassicalGroups.PoleFrequency

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {A a q D U w : ℝ}

def Sufficient (n : ℕ) (t w : ℝ) := w ≤ polePrice n t ∨ w ≤ currentPrice n t

theorem ordinary_price (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) (ha : 1 ≤ rate n t)
    (hD : 4*rate n t*band q ≤ D) (hD' : D ≤ 1) (h : harmonic n 1 t 1 ≤ 0) :
    (1-fraction n t-D)*currentPrice n t ≤ pressure n t := by
  have hi := Fin.pos b
  have hp := (exp_pos _).le.trans hq
  have he := rate_pos hi ht
  have hb : 0 ≤ band q := by unfold band;positivity
  have hc : 2*band q ≤ 1 := by nlinarith
  have hh := nonpositive_band hn b ht hq hu hb hc (by nlinarith [mul_nonneg hb (pow_nonneg hp 4)]) h
  have hC : 0 ≤ C n t := (C_sum hi ht).nonneg (tilted_nonneg hn ht)
  have hd : C n t - expense n t ≤ D*C n t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hD hC)
    rw [expense_eq,rate]
    field_simp
    linarith only [hh]
  rw [expense] at hd
  rw [currentPrice,pressure,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hd]

theorem insufficient (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (hs : Sharp n t A a q D U) (ha : 1 ≤ a) (hD : D ≤ 1-fraction n t)
    (hw : 0 ≤ w) (h : Sufficient n t w)
    (hg : pressure n t < (1-fraction n t-D)*w) :
    deriv (ShortTime.F b) t < 0 := by
  have he : 0 < harmonic n 1 t 1 := by
    by_contra! he
    apply hg.not_ge
    rcases h with h|h
    · have hp := Sharp.loss_bound hs
      apply le_trans _ (exposed hn b ht hs.kernel hs.small (ha.trans hs.lo) he)
      exact mul_le_mul (by linarith) h hw (by linarith)
    apply le_trans _ (ordinary_price hn b ht hs.kernel hs.small (ha.trans hs.lo)
      (Sharp.loss_bound hs) (by linarith [fraction_pos (Fin.pos b) ht]) he)
    exact mul_le_mul_of_nonneg_left h (by linarith)
  rw [harmonic,amplitude,spectrum_one b ht,Complex.neg_re,Complex.ofReal_re] at he
  exact neg_pos.mp (pos_of_mul_pos_right he (exp_pos _).le)
end
end HeatKernel.FirstFoot.Ensemble
