/-
Full support of every tilted product of the two-sided Bernoulli factors.
-/
import FirstFoot.DualAll
import FirstFoot.FullSupport

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

theorem repeated_step {f : ℕ → IntegerLaw} (h : Active f) {a : ℤ}
    (ha : ∀ᶠ i in atTop, 0 < (f i).mass a) (k : ℕ) :
    0 < h.law.mass (a*k) := by
  induction k generalizing f with
  | zero => simpa using h.mass_zero
  | succ k ih =>
    obtain ⟨i,hi⟩ := ha.exists
    have ho : ∀ᶠ j in atTop, 0 < (omitAt f i j).mass a := by
      filter_upwards [ha,eventually_gt_atTop i] with j hj hji
      simpa only [omitAt,if_neg hji.ne'] using hj
    rw [h.take_out i,Nat.cast_succ,mul_add,mul_one,add_comm]
    exact lt_of_lt_of_le (mul_pos hi (ih (h.omit i) ho)) ((f i).plus_lower _ _ _)

theorem product_full {U : ℤ → ℝ} (h : Tails U) (c : ℝ) : (h.law c).Full := by
  have hm (i : ℕ) : 0 < (RayCount.pair U c i).mass (-1) := by
    apply lt_of_lt_of_le _ ((bern (exp_pos (rightArg U c i))).plus_lower
      (bern (exp_pos (leftArg U c i))).flip 0 (-1))
    simp [bern,bit,IntegerLaw.flip]
    positivity
  intro j
  rcases le_total 0 j with hj|hj
  · have hp := repeated_step (h.active c) (Eventually.of_forall (pair_one U c)) j.natAbs
    rw [one_mul,Int.natAbs_of_nonneg hj] at hp
    exact hp
  have hp := repeated_step (h.active c) (Eventually.of_forall hm) (-j).natAbs
  rw [neg_one_mul,Int.natAbs_of_nonneg (neg_nonneg.mpr hj),neg_neg] at hp
  exact hp

end Edge

end
end HeatKernel.FirstFoot
