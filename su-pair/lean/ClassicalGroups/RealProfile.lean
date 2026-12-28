/-
Extend the Taylor representation of the desingularized determinant to a fixed interval.
-/
import ClassicalGroups.LayerDomain

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem sinc_pos (h : |D| < 1) : 0 < sinc (π*D) := by
  have hd := abs_lt.mp h
  rcases lt_trichotomy D 0 with h'|h'|h'
  · have h1 : π*D < 0 := mul_neg_of_pos_of_neg pi_pos h'
    rw [sinc_of_ne_zero h1.ne]
    exact div_pos_of_neg_of_neg (sin_neg_of_neg_of_neg_pi_lt h1 (by nlinarith [pi_pos])) h1
  · simp [h']
  have h1 : 0 < π*D := by positivity
  rw [sinc_of_ne_zero h1.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi h1 (by nlinarith [pi_pos])) h1

theorem off_wall (h : |D| < 1) (hd : D ≠ 0) : ¬ Lattice.wall D := by
  have hh := sinc_pos h
  rw [sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hd)] at hh
  intro he
  simp [show sin (π*D) = 0 from he] at hh

theorem shift_sum {f : ℝ → ℝ} {u : ℕ → ℝ}
    (h : ∀ x : ℝ, |x| < 1/6 → x ≠ 0 → HasSum (fun k => u k * x^k) (f x*x^m))
    (hc : ContinuousAt f 0) (hd : |D| < 1/6) (hne : D ≠ 0) :
    HasSum (fun k => u (k+m)*D^k) (f D) := by
  induction m generalizing u with
  | zero => simpa using h _ hd hne
  | succ m ih =>
    have hh : Represents u (fun x => f x*x^(m+1)) := by
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/6)),self_mem_nhdsWithin] with x hx hn
      exact h _ (by simpa [Real.norm_eq_abs] using hx) hn
    have he : u 0 = 0 := by
      rw [← hh.at_zero (hc.mul ((show ContinuousAt (fun x : ℝ => x) 0 from continuousAt_id).pow _))]
      simp
    apply ih (u:=fun k => u (k+1))
    intro x hx hn
    have hs := (hasSum_nat_add_iff' 1).mpr (h _ hx hn)
    simpa [pow_succ,he,← mul_assoc,hn] using hs.div_const x

theorem profile_sum (w : Scale m T z) (hd : |D| < 1/6) :
    HasSum (fun k => prefactor m T * amp m T k * D^k) (EdgeJets.profile m T D) := by
  by_cases h : D = 0
  · rw [h,(CentralCheck.profile_series w.win).at_zero (profile_continuous m w.pos).continuousAt]
    refine (hasSum_ite_eq (0:ℕ) (prefactor m T * amp m T 0)).congr_fun ?_
    intro k
    cases k <;> simp
  apply shift_sum (m:=m) (u:=fun k => prefactor m T * ((-1:ℝ)^m * exp T * total m T k))
    _ (profile_continuous m w.pos).continuousAt hd h
  intro x hx hn
  rw [EdgeJets.profile,K_bank m w.pos (off_wall (by linarith) hn),signedBank]
  simpa only [mul_assoc] using (((CentralCheck.power_bank w.win (D:=x)
    (by linarith)).mul_left ((-1:ℝ)^m * exp T)).mul_left (prefactor m T))
end
end HeatKernel.FirstFoot.Layer
