/-
The sine denominator contributes a strictly positive logarithmic fourth derivative to the kernel.
-/
import ClassicalGroups.EdgeAtTurn

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}


theorem sin_eq (x : ℝ) : cardinal x * (π*x) = sin (π*x) := by
  by_cases h : π*x = 0
  · simp [h]
  rw [cardinal,sinc_of_ne_zero h,div_mul_cancel₀ _ h]

theorem sin_scaled (k : ℕ) :
    (∑ i ∈ range (k+1), k.choose i * J i cardinal * iteratedDeriv (k-i) (fun x : ℝ => π*x) 0) =
      π^k * iteratedDeriv k sin 0 := by
  unfold J
  rw [← iteratedDeriv_fun_mul cardinal_analytic.contDiffAt (by fun_prop),
    show (fun x => cardinal x * (π*x)) = fun x => sin (π*x) from funext sin_eq,
    iteratedDeriv_comp_const_mul (by fun_prop : ContDiff ℝ (k:ℕ∞ω) sin)]
  simp only [mul_zero]

theorem s2_exact : s2 = -π^2/3 := by
  have h := sin_scaled 3
  have hc : deriv cos = fun x => -sin x := funext fun x => (hasDerivAt_cos x).deriv
  have hs : deriv sin = cos := funext fun x => (hasDerivAt_sin x).deriv
  norm_num [sum_range_succ,Nat.choose,iteratedDeriv_succ,hc,hs] at h
  apply mul_left_cancel₀ pi_pos.ne'
  unfold s2
  linarith

theorem s4_exact : s4 = π^4/5 := by
  have h := sin_scaled 5
  have hc : deriv cos = fun x => -sin x := funext fun x => (hasDerivAt_cos x).deriv
  have hs : deriv sin = cos := funext fun x => (hasDerivAt_sin x).deriv
  norm_num [sum_range_succ,Nat.choose,iteratedDeriv_succ,hc,hs] at h
  apply mul_left_cancel₀ pi_pos.ne'
  unfold s4
  linarith

theorem d4_le (m : ℕ) (T : ℝ) : d4 m T ≤ 3*d2 m T^2 := by
  rw [d4,s2_exact,s4_exact]
  linarith [show 0 ≤ (m:ℝ)*π^4 by positivity]
end
end HeatKernel.FirstFoot.EarlyPeak
