/-
Return the signed time operator to Haar normalization.
-/
import ClassicalGroups.SeriesAtZero

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open EdgeJets

theorem factor_log (m : ℕ) (ht : 0 < T) :
    log (prefactor m T) =
      (log (factorials m / (π^m*Lattice.constant m)) -
        log (factorials (m+1) / Lattice.constant (m+1)) + scale0 (m+1)) +
      dimHalf (m+1)*log T + rho (m+1)/T - decay (m+1)*T := by
  have ha := common_log (Nat.succ_pos m) ht
  have hf := factorials_pos m
  have hg := factorials_pos (m+1)
  have he := Lattice.constant_pos m
  have hh := Lattice.constant_pos (m+1)
  have hp := Turns.scale_pos (Nat.succ_pos m) ht
  rw [common,log_div (by positivity) hp.ne'] at ha
  rw [prefactor,div_mul_eq_div_div,log_mul (by positivity) (exp_pos _).ne',
    log_div (by positivity) hp.ne',log_exp,decay,div_eq_mul_one_div T]
  linarith

theorem factor_diff (m : ℕ) (ht : 0 < T) :
    HasDerivAt (prefactor m) (prefactor m T * (drift (↑(m+1:ℕ)) (π^2) T / T^2)) T := by
  let c := log (factorials m / (π^m*Lattice.constant m)) -
        log (factorials (m+1) / Lattice.constant (m+1)) + scale0 (m+1)
  have hp := (((((hasDerivAt_id' T).log ht.ne').const_mul (dimHalf (m+1))).const_add c).fun_add
    ((hasDerivAt_const T (rho (m+1))).div (hasDerivAt_id' T) ht.ne')).fun_sub
    ((hasDerivAt_id' T).const_mul (decay (m+1)))
  have he : HasDerivAt (fun t => log (prefactor m t))
      (drift (↑(m+1:ℕ)) (π^2) T / T^2) T := by
    refine (hp.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with t h
      exact factor_log m h
    rw [drift,dimHalf,rho,decay]
    field_simp
    ring
  have hg := he.exp
  rw [exp_log (prefactor_pos m ht)] at hg
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with t h
  exact (exp_log (prefactor_pos m h)).symm

theorem at_center (w : EdgeRange m T) :
    F (0:Fin (m+1)) (π^2/T) = prefactor m T * actual m 0 T := by
  simpa [EdgeJets.profile,actual,damp_zero,K_zero] using profile_derivative w 0
end
end HeatKernel.FirstFoot.CentralCheck
