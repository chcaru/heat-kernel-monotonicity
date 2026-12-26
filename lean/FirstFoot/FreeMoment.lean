/-
Exponential tails absorb any fixed additive increment in a row observable.
-/
import FirstFoot.FreeGrowth

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pinning

open IntegerLaw Laurent RayCount Contour Sampling

variable {n : ℕ} {X w B : ℤ → ℝ} {T c b : ℝ}

theorem absorb (x : ℝ) : x * exp (-x) ≤ 2 * exp (-(x/2)) := by
  calc
    _ ≤ 2 * exp (x/2) * exp (-x) := by
        exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (x/2)]) (exp_pos _).le
    _ = _ := by rw [mul_assoc,← exp_add]; ring_nf

theorem distance_cost (hx : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    Summable fun i => |X i-c| * odds X c i := by
  have hr : OrderedLift n (T/2) (fun i => X i/2) :=
    ⟨fun _ _ h => by exact div_lt_div_of_pos_right (hx.strict h) (by norm_num),
      fun i => by rw [hx.shift]; ring⟩
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (odds_pos _ _ _).le)
    (fun i => ?_) ((hr.summable_odds (by positivity) (c/2)).mul_left 2)
  simp only [odds]
  split_ifs with h
  · have hu := (hx.strict.monotone h).trans hi.1.le
    rw [abs_of_nonpos (sub_nonpos.mpr hu),neg_sub,← sub_div,← neg_sub c (X i),
      neg_div]
    exact absorb _
  have hu := hi.2.le.trans (hx.strict.monotone (show (1:ℤ) ≤ i by omega))
  rw [abs_of_nonneg (sub_nonneg.mpr hu),← neg_sub (X i) c,← neg_sub (X i/2) (c/2),← sub_div]
  exact absorb _

theorem weighted (hx : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) (hb : Summable B)
    (hw : ∀ i, w (i+n) = w i+b) :
    Summable fun i => weight X c B i * w i := by
  obtain ⟨C,hC⟩ := affine_bound hx ht hw c
  have hu : Summable fun i => |w i| * odds X c i := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (odds_pos _ _ _).le)
      (fun i => ?_) (((hx.summable_odds ht c).mul_left C).add
        ((distance_cost hx ht hi).mul_left |b/(2*T)|))
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hC i) (odds_pos X c i).le
  refine ((Mixed.cost hx hi hu).test hb).neg.congr fun i => ?_
  simp only [weight,ct,smul_conv,Pi.smul_apply,smul_eq_mul]
  ring

end Pinning

end
end HeatKernel.FirstFoot
