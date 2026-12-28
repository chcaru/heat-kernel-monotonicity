/-
Bounds independent of the dimension when T exceeds n²/16 and an absolute multiple of n.
-/
import ClassicalGroups.Reversal

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


structure Plateau (n : ℕ) (T : ℝ) : Prop extends Window n T where
  hn : 2 ≤ n
  order : (n:ℝ)^2/16 ≤ T
  small : 2 * (exp 64 + 4) * (n:ℝ) ≤ exp (-16) * T

theorem Plateau.npos (p : Plateau n T) : 0 < n := by have := p.hn;omega

theorem Plateau.mono (p : Plateau n T) (h : T ≤ t) : Plateau n t :=
  ⟨p.toWindow.mono h,p.hn,p.order.trans h,p.small.trans (by gcongr)⟩

theorem plateau_fixed (hn : 2 ≤ n) : ∀ᶠ T : ℝ in atTop, Plateau n T := by
  filter_upwards [window_fixed n,eventually_ge_atTop ((n:ℝ)^2/16),
    eventually_ge_atTop (2*(exp 64+4)*n/exp (-16))] with T h a b
  exact ⟨h,hn,a,by linarith [(div_le_iff₀ (exp_pos _)).mp b]⟩

theorem plateau_wide :
    ∀ᶠ n : ℕ in atTop, Plateau n ((n:ℝ)^2/16) := by
  filter_upwards [window_wide,eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (32*(exp 64+4)/exp (-16)))] with n h a b
  refine ⟨h,a,le_rfl,?_⟩
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (exp_pos _)).mp b)
    (by positivity : (0:ℝ) ≤ n)]

theorem arg_norm (a : ℕ) (z : ℂ) : ‖argument a z‖ = (a:ℝ)^2/(2*‖z‖) := by
  rw [argument,norm_div,norm_pow,Complex.norm_natCast,norm_mul,norm_neg,Complex.norm_ofNat]

theorem disk_arg (p : Plateau n T) (hz : z ∈ Metric.closedBall (T:ℂ) (T/4)) :
    z ≠ 0 ∧ ‖argument n z‖ ≤ 16 ∧ ‖reverseFactor n z‖ ≤ 1 := by
  have ht := p.pos
  have hr := (on_disk ht hz).2.2
  have hl : 0 < ‖z‖ := by linarith
  refine ⟨norm_pos_iff.mp hl,?_,?_⟩
  · rw [arg_norm,div_le_iff₀ (by positivity)]
    linarith [p.order]
  rw [reverseFactor,norm_div,Complex.norm_natCast,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,
    div_le_one (by positivity)]
  have h : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  refine le_trans (show ((n-1).factorial:ℝ) ≤ ((n-1:ℕ):ℝ)^(n-1) by
    exact_mod_cast Nat.factorial_le_pow _) (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith [p.rank]
end
end HeatKernel.FirstFoot.ShortTime
