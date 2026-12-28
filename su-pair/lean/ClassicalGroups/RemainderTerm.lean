/-
Complex bounds on individual summands in the tail.
-/
import ClassicalGroups.RemainderBudget

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open Lattice (Fiber)

def extended (m h : ℕ) (v : Fiber (m+1) 1) (z : ℂ) :=
  Complex.exp (-z*(↑(cost v.val)-1)) * (cj v.val (m+h) z).det

theorem extended_diff (m h : ℕ) (v : Fiber (m+1) 1) :
    Differentiable ℂ (extended m h v) := by
  unfold extended
  simp only [Matrix.det_apply',cj,Matrix.of_apply,B]
  fun_prop

theorem disk_six {z : ℂ} (hz : z ∈ Metric.ball (T:ℂ) (1/32)) (ht : 0 ≤ T) :
    ‖z‖ ≤ T+1/32 ∧ T-1/32 ≤ z.re := by
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have hu := norm_sub_norm_le z (T:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hu
  have hh := Complex.re_le_norm ((T:ℂ)-z)
  rw [norm_sub_rev,Complex.sub_re,Complex.ofReal_re] at hh
  exact ⟨by linarith,by linarith⟩

theorem rem_term {R h : ℕ} {z : ℂ} (v : Fiber (m+1) 1)
    (hu : reserves m R = true) (ht : (↑(m+1:ℕ):ℝ) ≤ T) (hh : h ≤ 4)
    (hv : (R:ℝ)+1 ≤ cost v.val) (hz : z ∈ Metric.ball (T:ℂ) (1/32)) :
    ‖extended m h v z‖ ≤ (1/100000000000 * exp (-T)) * exp (-cost v.val) := by
  obtain ⟨hn,_,hr,_⟩ := allowed hu
  have hs : 5 ≤ T := le_trans (by exact_mod_cast hn) ht
  have hc : (3:ℝ) ≤ R := by exact_mod_cast hr
  obtain ⟨ha,hb⟩ := disk_six hz (by linarith)
  have hd := det_estimate v (q:=m+h) le_rfl
    (by push_cast at ht;linarith : (m:ℝ) ≤ T+1/32) ha
  have he : (m+1).factorial * (7:ℝ)^(m*(m+1)/2) * 6^h ≤ sixSize m := by
    rw [sixSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hh).trans (by norm_num)
  have hf : -z.re*(cost v.val-1)+(T+1/32)/3*cost v.val ≤ rate T R + -cost v.val := by
    unfold rate
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ cost v.val-1 by linarith),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*T/3-1.05 by linarith)]
  rw [extended,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.sub_re,
    Complex.ofReal_re,Complex.one_re,Complex.sub_im,Complex.one_im,Complex.ofReal_im,sub_zero,
    mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right he
    (by positivity))) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (allowance hu ht) (exp_pos _).le)
  rw [mul_left_comm,← exp_add,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hf) (by positivity)
end
end HeatKernel.FirstFoot.CentralCheck
