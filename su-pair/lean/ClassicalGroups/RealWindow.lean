/-
A common short-time window and a summable majorant on its complex disks.
-/
import ClassicalGroups.CostBound

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def theta := ∑' k : ℤ, exp (-(k:ℝ)^2)

theorem one_gauss : HasSum (fun k : ℤ => exp (-(k:ℝ)^2)) theta := by
  apply Summable.hasSum
  simpa [Gaussian.atom,wave] using Gaussian.atom_sum 0 0 0 0 zero_lt_one

theorem gauss (n : ℕ) :
    HasSum (fun v : Fin n → ℤ => exp (-cost v)) (theta^n) := by
  have h := independent (n := n) (fun _ => one_gauss)
  simpa [cost,← exp_sum,sum_neg_distrib] using h

structure Window (n : ℕ) (T : ℝ) : Prop where
  large : 32 ≤ T
  rank : 1024*n ≤ T
  total : theta*n ≤ T/4

theorem Window.pos (w : Window n T) : 0 < T := by linarith [w.large]

theorem Window.mono (w : Window n T) (h : T ≤ t) : Window n t :=
  ⟨w.large.trans h,w.rank.trans h,by linarith [w.total]⟩

theorem Window.mass (w : Window n T) : exp (-T/2)*theta^n ≤ exp (-T/4) := by
  have ht : 0 ≤ theta := one_gauss.nonneg (fun _ => (exp_pos _).le)
  have he := pow_le_pow_left₀ ht (show theta ≤ exp theta by linarith [add_one_le_exp theta]) n
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith [w.total]

theorem window_fixed (n : ℕ) : ∀ᶠ T : ℝ in atTop, Window n T := by
  filter_upwards [eventually_ge_atTop (32:ℝ),eventually_ge_atTop (1024*(n:ℝ)),
    eventually_ge_atTop (4*theta*n)] with T h a b
  exact ⟨h,a,by linarith⟩

theorem window_wide :
    ∀ᶠ n : ℕ in atTop, Window n ((n:ℝ)^2/16) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16384:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (64*theta))] with n h a
  constructor <;> nlinarith

theorem on_disk (ht : 0 < T) (hz : z ∈ Metric.closedBall (T:ℂ) (T/4)) :
    ‖z‖ ≤ 2*T ∧ 3*T/4 ≤ z.re ∧ 3*T/4 ≤ ‖z‖ := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have hu := norm_sub_norm_le z (T:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hu
  have hh := Complex.re_le_norm ((T:ℂ)-z)
  rw [norm_sub_rev,Complex.sub_re,Complex.ofReal_re] at hh
  exact ⟨by linarith,by linarith,by linarith [Complex.re_le_norm z]⟩


theorem atom_bound {j : ℤ} (hj : j ≤ 1) (v : Fiber n j) (hv : 2 ≤ cost v.val - j)
    (w : Window n T) (hz : z ∈ Metric.closedBall (T:ℂ) (T/4)) :
    ‖atom v z‖ ≤ exp (-T/2) * exp (-cost v.val) := by
  obtain ⟨hs,hr,_⟩ := on_disk w.pos hz
  rw [atom,norm_mul,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (jets_bound v.val w.pos w.rank hs) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp,show (j:ℂ) = ↑(j:ℝ) by simp,← Complex.ofReal_sub,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
  have hj' : (j:ℝ) ≤ 1 := by exact_mod_cast hj
  have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ cost v.val - j by linarith)
  have ha := mul_le_mul_of_nonneg_left hv (show 0 ≤ T/2 by linarith [w.large])
  have hb := mul_le_mul_of_nonneg_left hj' w.pos.le
  have hc := mul_le_mul_of_nonneg_right w.large (show 0 ≤ cost v.val - j by linarith)
  linarith
end
end HeatKernel.FirstFoot.ShortTime
