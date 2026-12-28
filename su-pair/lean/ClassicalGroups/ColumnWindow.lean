/-
Uniform column bounds and the Gaussian gap away from the one-step lifts.
-/
import ClassicalGroups.Twelve

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


variable {k : ℤ} {j : ℕ}

theorem column (w : Range n T) (hq : q ≤ n-1+j) (hz : ‖z‖ ≤ T+1) :
    ∑ i : Fin n, ‖B q (consecutive n i) (k:ℂ) z‖ ≤
      12^j * exp (0.615*T*(k:ℝ)^2) := by
  by_cases hk : k = 0
  · simp only [hk,Int.cast_zero,B_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero,mul_one]
    by_cases h : ∃ i : Fin n, consecutive n i = q
    · obtain ⟨i,rfl⟩ := h
      simpa [index_inj.eq_iff,apply_ite] using (one_le_pow₀ (n := j) (show (1:ℝ) ≤ 12 by norm_num))
    push Not at h
    simp [h]
  have hx (i : Fin n) := entry_rank hk hq (show consecutive n i ≤ n-1 by have := index_lt i;omega) hz
  refine (sum_le_sum (s := univ) (fun i _ => hx i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (size_le n) (by positivity)).trans ?_) (by positivity)
  rw [← exp_add,exp_le_exp,Nat.cast_sub w.npos,Nat.cast_one]
  have he := mul_le_mul_of_nonneg_right w.rank (sq_nonneg (k:ℝ))
  have hh := mul_le_mul_of_nonneg_left (int_one hk) (by positivity : 0 ≤ (n:ℝ)/16+2)
  linarith [int_one hk,mul_nonneg (by positivity : 0 ≤ (n:ℝ)) (sq_nonneg (k:ℝ))]

theorem sum_column (w : Range n T) (hq : q < n) (hz : ‖z‖ ≤ T+1) :
    ∑ i : Fin n, ‖B q (consecutive n i) (k:ℂ) z‖ ≤ exp (0.615*T*(k:ℝ)^2) := by
  simpa only [pow_zero,one_mul] using column (k:=k) w (j:=0) (by omega : q ≤ n-1+0) hz

theorem det_cols (w : Range n T) (v : Fin n → ℤ) (hz : ‖z‖ ≤ T+1) :
    ‖(jets v z).det‖ ≤ exp (0.615*T*cost v) := by
  rw [cost,mul_sum,exp_sum]
  refine (det_bound _).trans (prod_le_prod (fun i _ => by positivity) fun i _ => ?_)
  exact sum_column w (index_lt i) hz

def exponent (T : ℝ) := 5-0.15*T

theorem gap (w : Range n T) {d : ℝ} (hd : 3 ≤ d) {x : ℝ} (hx : T-1 ≤ x) :
    exp (-x*(d-1))*exp (0.615*T*d) ≤ exp (exponent T) * exp (-d) := by
  rw [← exp_add,← exp_add,exp_le_exp,exponent]
  linarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ d-1),
    mul_nonneg (sub_nonneg.mpr w.size) (sub_nonneg.mpr hd),w.size]

theorem tail_point (w : Range n T) (v : Fiber n 1) (hv : 3 ≤ cost v.val)
    (hz : z ∈ Metric.ball (T:ℂ) 1) :
    ‖ShortTime.atom v z‖ ≤ exp (exponent T)*exp (-cost v.val) := by
  obtain ⟨h1,h2,_⟩ := w.disk hz
  rw [ShortTime.atom,norm_mul,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (det_cols w v.val h1) (exp_pos _).le).trans ?_
  simpa using gap w hv h2
end
end HeatKernel.FirstFoot.EarlyPeak
