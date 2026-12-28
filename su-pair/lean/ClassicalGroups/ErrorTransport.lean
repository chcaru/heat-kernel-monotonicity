/-
Transport the certified coefficient error to the two time operators.
-/
import ClassicalGroups.DiscountedPowers

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k q r : ℕ} {t T : ℝ}

variable {f : ℝ → ℝ}

structure Controlled (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop where
  smooth : DifferentiableAt ℝ f x
  twice : DifferentiableAt ℝ (deriv f) x
  val : |f x| ≤ remSize n x
  first : |deriv f x| ≤ 64*remSize n x
  second : |deriv (deriv f) x| ≤ 8192*remSize n x

namespace Controlled
variable (w : Span n T) (h : Controlled n f T)
include w h

theorem raw_score : |score n (π^2) f T| ≤ 84*(T^2*remSize n T) := by
  have hp : 0 ≤ remSize n T := by unfold remSize;positivity
  rw [score]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg T)]
  exact (add_le_add (mul_le_mul w.drift_bounds.1 h.val (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left h.first (sq_nonneg T))).trans_eq (by ring)

theorem raw_deriv : |deriv (score n (π^2) f) T| ≤ 10000*(T^2*remSize n T) := by
  have ht := w.pos
  have hh : T ≤ T^2 := by nlinarith [w.large]
  have hp : 0 ≤ remSize n T := by unfold remSize;positivity
  have ha : |drift n (π^2) T+2*T| ≤ 22*T^2 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_of_pos (show 0 < 2*T by positivity)]
    linarith [w.drift_bounds.1]
  rw [(has_score _ _ h.smooth h.twice).deriv]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg T)]
  refine (add_le_add (add_le_add (mul_le_mul w.drift_bounds.2 h.val
    (abs_nonneg _) (by positivity)) (mul_le_mul ha h.first (abs_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left h.second (sq_nonneg T))).trans ?_
  linarith [mul_le_mul_of_nonneg_right hh hp,mul_nonneg (sq_nonneg T) hp]

theorem score_small : |score n (π^2) f T| ≤ 1/1000000 := by
  exact (raw_score w h).trans (by linarith [w.discounted (show 2 ≤ 3 by decide)])

theorem check_small : |check n (π^2) f T| ≤ 1/10 := by
  have ht := w.pos
  have hn := w.real
  have hp : 0 ≤ remSize n T := by unfold remSize;positivity
  rw [check,shape]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hn,abs_of_nonneg (sub_nonneg.mpr w.time)]
  refine (add_le_add (mul_le_mul w.time (raw_score w h) (abs_nonneg _) ht.le)
    (mul_le_mul (sub_le_self T hn.le) (raw_deriv w h) (abs_nonneg _) ht.le)).trans ?_
  linarith [w.discounted (show 3 ≤ 3 by decide)]

end Controlled
end
end HeatKernel.FirstFoot.CentralCheck
