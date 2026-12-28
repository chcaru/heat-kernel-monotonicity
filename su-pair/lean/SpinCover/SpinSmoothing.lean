/-
Uniform bounds on polynomial evolution and its spatial derivatives away from initial time.
-/
import SpinCover.SpinJensen

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem energy_left (g : GroupEl n) (f : Space n) :
    energy ((Change.left g).pull f) = energy f :=
  integral_mul_left_eq_self (μ:=haar n) (fun x => f x * f x) g

def major (hn : 2 ≤ n) (s : ℝ) := 2*‖downstairs hn 1 s‖

theorem major_nn (hn : 2 ≤ n) (s : ℝ) : 0 ≤ major hn s := mul_nonneg (by norm_num) (norm_nonneg _)

theorem Flow.uniform (hn : 2 ≤ n) (he : Even n) (p : Flow a m u)
    (hs : 0 < s) (ht : s ≤ t) : ‖u t‖^2 ≤ major hn s * energy (u 0) := by
  have h₁ : 0 ≤ major hn s * energy (u 0) := mul_nonneg (major_nn ..) (energy_nonneg _)
  have hh : ‖u t‖ ≤ √(major hn s * energy (u 0)) := by
    apply ((u t).norm_le (Real.sqrt_nonneg _)).mpr
    intro g
    have h := ((p.shift (t-s)).change (by omega) he (Change.left g)).smooth_at hn he hs 1
    rw [energy_left] at h
    simp only [sub_add_cancel,add_zero,Change.eval,Change.left,mul_one] at h
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (p.contracts (sub_nonneg.mpr ht)) (major_nn ..))
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt h₁)

theorem Flow.after (hn : 2 ≤ n) (he : Even n) (p : Flow a m u)
    (hs : 0 < s) (ht : 2*s ≤ t) :
    ‖u t‖^2 ≤ major hn s * energy (u s) := by
  simpa only [add_sub_cancel,add_zero] using
    (p.shift s).uniform hn he hs (show s ≤ t-s from by linarith)

theorem Flow.field_energy (hn : 0 < n) (he : Even n) (p : Flow a m u)
    (X : Tangent n) (hst : s < t) :
    energy (field X (u t)) ≤ a.coeffSq X / (2*(t-s)) * energy (u s) := by
  refine (a.directional (p.mem t) X).trans ?_
  refine (mul_le_mul_of_nonneg_left (p.gradient_bound hn he hst) (a.coeff_nonneg X)).trans_eq ?_
  ring
end
end HeatKernel.Spin
