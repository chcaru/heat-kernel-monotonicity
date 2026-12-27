/-
After the tilt only the repeated turn contributes at winding
one to leading order. The separate turn is exponentially smaller.
-/
import FootCurvature.Gaussian

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

variable {v y t : ℝ} {σ k r : ℕ}

theorem tail_one (σ k : ℕ) (y v t : ℝ) :
    tail σ k y v t 1 = wave σ 1 * (1+y)^k * exp (-(2*y*t)) := by
  rw [tail,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,spike,if_neg one_ne_zero,
    sub_zero,scaled_expr,Int.cast_zero,Int.cast_one,zero_add,mul_left_comm,
    ← exp_add,Terminal.cost,Terminal.cost]
  congr 2
  ring

theorem initial (σ k : ℕ) (hv' : v < 1) (hy : 0 ≤ y) (hu : y < v)
    (b : ℝ) (hb : Tendsto (fun t => tail σ k y v t 1) atTop (𝓝 b)) :
    Lead (1-v) 0 (row σ y v 0 k) (fun _ => y^k) b := by
  have hs := (scaled_sum σ k 0 y v one_pos).summable.norm.mul_left (exp (1-v))
  refine ⟨tail σ k y v,⟨hb,_,hs,?_⟩,?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact ⟨tail_rapid σ k y v (one_pos.trans_le ht),tail_bound σ k hv' hy hu ht⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact tail_identity σ k y v ht

theorem zero_lead (σ k : ℕ) (hv : 0 < v) (hv' : v < 1) :
    Lead (1-v) 0 (fun t x => moment σ k 0 t (v*t+x))
      (fun _ => pivot 0 k) (wave σ 1) := by
  have h := initial σ k hv' le_rfl hv (wave σ 1) (by simp [tail_one])
  unfold row at h
  simpa only [Terminal.cost,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,exp_zero,
    pow_zero,one_mul,pureColumn,pivot,zero_pow_eq,Nat.factorial_zero,Nat.cast_one] using h

theorem positive_lead (σ k : ℕ) (hv' : v < 1) (hy : 0 < y) (hu : y < v) :
    Lead (1-v) 0 (row σ y v 0 k) (fun _ => y^k) 0 := by
  apply initial σ k hv' hy.le hu
  have h := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show 0 < 2*y from by positivity))).const_mul (wave σ 1*(1+y)^k)
  simpa only [mul_zero,tail_one,Function.comp_apply,id_eq] using h

end
end HeatKernel.FirstFoot.FootCurvature
