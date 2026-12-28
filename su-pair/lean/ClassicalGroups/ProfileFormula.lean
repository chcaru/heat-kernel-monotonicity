/-
Exact separation of the profile, its first correction and the analytic error.
-/
import ClassicalGroups.LogControl

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def shape (z D : ℝ) := -log (cardinal D) - z/2*D^2
def adjust (z D : ℝ) := z*(D+D^2/2) + log ((1-slow z*D)/(1+rate z*D))
def profileLog (m : ℕ) (T D : ℝ) := log (K m T D/K m T 0)
def residue (m : ℕ) (T z D : ℝ) := profileLog m T D - m*shape z D - adjust z D

def drift (a : ℝ) (s : ℂ) := a*(s+s^2/2)
def correction (z : ℝ) (s : ℂ) :=
  drift z s + Complex.log (1+(-slow z:ℝ)*s) - Complex.log (1+(rate z:ℂ)*s)
def small (m : ℕ) (T z : ℝ) (s : ℂ) :=
  offset m T z s - offset m T z 0 - drift (z/(m+1)) s

theorem split_log (w : Domain m T z) (hd : |D| < 1/32) :
    log (rescaled m T D) =
      log (K m T D) - speed m T*D + bend m T*D^2 + m * log (cardinal D) -
        log (prefactor m T*ell m T) := by
  have hp := kernel_positive w hd
  have hs := prefactor_pos m w.pos
  have he := ell_pos w.toScale
  have hc := sinc_pos (D:=D) (by linarith)
  rw [rescaled,EdgeJets.profile,damp,log_div (by positivity) (by positivity),
    log_mul hp.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (exp_pos _).ne',log_pow,log_exp,log_exp,cardinal]
  ring

theorem exact_log (w : Domain m T z) (hd : |D| < 1/32) :
    residue m T z D = restrictR (small m T z) D := by
  have hp := kernel_positive w hd
  have hs := plus_pos w.toScale hd
  have hm := minus_pos w.toScale hd
  have h0 := K_pos m w.pos
  have hu : |(0:ℝ)| < 1/32 := by norm_num
  have hh : restrictR (small m T z) D =
      restrictR (offset m T z) D - restrictR (offset m T z) 0 - z/(m+1)*(D+D^2/2) := by
    simp [restrictR,small,drift,← Complex.ofReal_pow,-Complex.ofReal_div]
  rw [hh,log_identity w hd,log_identity w hu,split_log w hd,split_log w hu,
    lead_eq w.toScale hd,mul_div_assoc,log_mul w.rho_pos.ne' (div_pos hm hs).ne',
    show leading z 0 = rho z by simp [rho,leading],cardinal_zero,log_one,
    residue,profileLog,shape,adjust,log_div hp.ne' h0.ne',speed,bend]
  push_cast
  have he : T = m*z/2 := by linarith [w.eq]
  rw [he]
  field_simp
  ring

theorem correction_eq (w : Scale m T z) (hd : |D| < 1/32) :
    adjust z D = restrictR (correction z) D := by
  have hs := plus_pos w hd
  have hm := minus_pos w hd
  rw [adjust,log_div hm.ne' hs.ne',restrictR,correction,
    show (1:ℂ)+↑(-slow z)*(D:ℂ) = ↑(1-slow z*D) by push_cast;ring,
    show (1:ℂ)+↑(rate z)*(D:ℂ) = ↑(1+rate z*D) by push_cast;rfl,← Complex.ofReal_log hm.le,
    ← Complex.ofReal_log hs.le]
  simp [drift,← Complex.ofReal_pow]
  ring
end
end HeatKernel.FirstFoot.Layer
