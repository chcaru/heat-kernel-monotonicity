/-
Convergence of the open-column determinant as a series in the displacement for the wider time window.
-/
import ClassicalGroups.WindowTime

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}


theorem jet_all (v : Fin (m+1) → ℤ) (w : Range (m+1) T) {j : ℕ} (hq : q ≤ m+j) :
    |(jet v q T).det| ≤ exp (0.615*T*cost v) * 12^j := by
  have hz : ‖(T:ℂ)‖ ≤ T+1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.pos];linarith
  rw [cost,mul_sum,exp_sum,Fin.prod_univ_succ,mul_right_comm]
  refine (jet_norm v q T).trans ?_
  rw [Fin.prod_univ_succ]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simp only [cx,Matrix.of_apply,if_true]
    rw [mul_comm]
    exact column w (by omega) hz
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  simp only [cx,Matrix.of_apply,Fin.succ_ne_zero,if_false]
  exact sum_column w (by have := width_index i.succ;omega) hz

theorem exp12 : (12:ℝ) ≤ exp 7 := by linarith [base_le,exp_le_exp.mpr (by norm_num : (26:ℝ)/10 ≤ 7)]

theorem double_sum (w : Range (m+1) T) (hd : exp 7 * |D| < 1) :
    Summable (Function.uncurry (fun v : Slice m => fun q : ℕ => piece v T q * D^q)) := by
  have hm : Summable fun v : Slice m => exp (-cost v.val) :=
    (gauss (m+1)).summable.subtype (fun v => ∑ i, v i = 1)
  have hi := summable_geometric_of_lt_one (by positivity) hd
  apply (hm.mul_of_nonneg hi (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)).of_norm_bounded
  rintro ⟨v,q⟩
  simp only [Function.uncurry,piece,Real.norm_eq_abs,abs_mul,abs_pow,abs_exp,mul_pow]
  have hp := mul_le_mul_of_nonneg_left (le_trans (jet_all v.val w (j:=q) (by omega : q ≤ m+q)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) exp12 q) (by positivity))) (exp_pos (-T*cost v.val)).le
  rw [← mul_assoc,← exp_add] at hp
  rw [← mul_assoc _ _ (|D|^q)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply exp_le_exp.mpr
  have h : 0 ≤ cost v.val := by unfold ShortTime.cost;positivity
  nlinarith [w.size]


theorem power_bank (w : Range (m+1) T) (hd : exp 7 * |D| < 1) :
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



theorem profile_series (w : Range (m+1) T) :
    Represents (fun q => prefactor m T * amp m T q) (EdgeJets.profile m T) := by
  apply Represents.shift (m := m) (a := fun q => prefactor m T *
    ((-1:ℝ)^m * exp T * total m T q)) _ (profile_continuous m w.pos).continuousAt
  filter_upwards [punctured] with D h
  rw [EdgeJets.profile,K_bank m w.pos h.1,signedBank]
  simpa only [mul_assoc] using (((power_bank w h.2).mul_left
    ((-1:ℝ)^m * exp T)).mul_left (prefactor m T))

theorem profile_derivative (w : Range (m+1) T) (q : ℕ) :
    iteratedDeriv q (EdgeJets.profile m T) 0 = q.factorial * (prefactor m T * amp m T q) :=
  (profile_series w).derivative (profile_continuous m w.pos).continuousAt q
end
end HeatKernel.FirstFoot.EarlyPeak
