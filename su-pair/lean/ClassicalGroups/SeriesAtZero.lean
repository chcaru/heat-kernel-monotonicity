/-
A convergent series for the first-edge jet over the full finite-degree time range.
-/
import ClassicalGroups.CheckedRoot

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open Wronskians EdgeJets
open Lattice (Fiber wall)

variable {D : ℝ}

structure EdgeRange (m : ℕ) (T : ℝ) : Prop where
  order : (m:ℝ) ≤ T
  time : 2 ≤ T

theorem EdgeRange.pos (w : EdgeRange m T) : 0 < T := by linarith [w.time]

def costBound (m : ℕ) := (m+1).factorial * (7:ℝ)^(m*(m+1)/2)

theorem summable_piece (w : EdgeRange m T) (v : Slice m) (q : ℕ) :
    |piece v T q| ≤ costBound m * exp (-cost v.val) * 6^q := by
  have ht : ‖(T:ℂ)‖ ≤ T := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.pos]
  have hd := det_estimate v.val (by omega : q ≤ m+q) w.order ht
  rw [← det_real,Complex.norm_real,Real.norm_eq_abs] at hd
  have hm : 0 ≤ cost v.val := by unfold cost;positivity
  have he : exp (-T*cost v.val)*exp (T/3*cost v.val) ≤ exp (-cost v.val) := by
    rw [← exp_add,exp_le_exp]
    nlinarith [w.time]
  rw [piece,abs_mul,abs_exp]
  refine (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans ?_
  unfold costBound
  calc
    _ = (m+1).factorial * (7:ℝ)^(m*(m+1)/2) *
      (exp (-T*cost v.val)*exp (T/3*cost v.val))*6^q := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
      le_rfl (by positivity) (by positivity)

theorem double_sum (w : EdgeRange m T) (hd : 6 * |D| < 1) :
    Summable (Function.uncurry (fun v : Slice m => fun q : ℕ => piece v T q * D^q)) := by
  have hm : Summable fun v : Slice m => costBound m * exp (-cost v.val) :=
    ((gauss (m+1)).summable.subtype (fun v => ∑ i, v i = 1)).mul_left _
  have hi := summable_geometric_of_lt_one (by positivity) hd
  apply (hm.mul_of_nonneg hi (fun _ => by dsimp [costBound];positivity)
    (fun _ => by dsimp;positivity)).of_norm_bounded
  rintro ⟨v,q⟩
  simp only [Function.uncurry,Real.norm_eq_abs,abs_mul,abs_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (summable_piece w v q) (by positivity)

theorem power_bank (w : EdgeRange m T) (hd : 6 * |D| < 1) :
    HasSum (fun q => total m T q * D^q) (bank m T D 1) := by
  have hs := double_sum w hd
  have he (v : Slice m) : HasSum (fun q => piece v T q * D^q)
      (exp (-T*cost v.val) * (openJets v.val T D).det) := by
    simpa only [piece,mul_assoc] using
      (jet_series v.val T D).mul_left (exp (-T*cost v.val))
  simp only [total,← tsum_mul_right]
  refine hs.prod_symm.prod.hasSum_iff.mpr ?_
  refine hs.tsum_comm.trans ?_
  exact tsum_congr fun v => (he v).tsum_eq



theorem profile_series (w : EdgeRange m T) :
    Represents (fun q => prefactor m T * amp m T q) (EdgeJets.profile m T) := by
  apply Represents.shift (m := m) (a := fun q => prefactor m T *
    ((-1:ℝ)^m * exp T * total m T q)) _ (profile_continuous m w.pos).continuousAt
  filter_upwards [punctured] with D h
  rw [EdgeJets.profile,K_bank m w.pos h.1,signedBank]
  simpa only [mul_assoc] using (((power_bank w (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show 6 ≤ exp 7 by linarith [EarlyPeak.exp12]) (abs_nonneg _)) h.2)).mul_left
    ((-1:ℝ)^m * exp T)).mul_left (prefactor m T))

theorem profile_derivative (w : EdgeRange m T) (q : ℕ) :
    iteratedDeriv q (EdgeJets.profile m T) 0 = q.factorial * (prefactor m T * amp m T q) :=
  (profile_series w).derivative (profile_continuous m w.pos).continuousAt q
end
end HeatKernel.FirstFoot.CentralCheck
