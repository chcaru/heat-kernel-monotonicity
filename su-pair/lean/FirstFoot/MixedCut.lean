/-
The two directions of geometric expansion correspond exactly to the centered CDF test.
-/
import FirstFoot.MixedRegular

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t c : ℝ} {Y p : Coeff}

theorem factor_at (hr : OrderedLift m t Y) (hi : Inside Y c) (i k : ℤ) :
    tail Y c i (-k) * twist p k =
      p k * cut (exp (c-Y i)) k - (if k = 0 then stepOne i * p 0 else 0) := by
  rw [tail,odds,stepOne,cut,twist]
  rcases le_or_gt i 0 with h|h
  · have he := (hr.strict.monotone h).trans_lt hi.1
    have ha : ¬exp (c-Y i) ≤ 1 := not_le.mpr (one_lt_exp_iff.mpr (by linarith))
    rw [if_pos h,if_pos h,if_neg h.not_gt,if_neg ha,Pi.neg_apply,rev,neg_neg,powers]
    rcases le_or_gt k 0 with hk|hk
    · simp [hk.not_gt]
    rw [if_pos hk,if_pos hk,if_neg hk.ne',inv_neg,← exp_neg,neg_sub,
      ← neg_one_mul (exp (Y i-c)),mul_pow,show k.toNat = k.natAbs by omega]
    ring
  have he := hi.2.trans_le (hr.strict.monotone (by omega : 1 ≤ i))
  have ha : exp (c-Y i) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [if_neg h.not_ge,if_neg h.not_ge,if_pos h,if_pos ha,powers]
  rcases lt_trichotomy k 0 with hk|hk|hk
  · rw [if_pos (by omega),if_pos hk.le,if_neg hk.ne,← neg_one_mul (exp (c-Y i)),
      mul_pow,show (-k).toNat = k.natAbs by omega]
    ring
  · simp [hk]
  simp [hk.not_ge,hk.ne',hk.le.not_gt]

theorem factor_test (hr : OrderedLift m t Y) (hi : Inside Y c) (hp : Summable p) (i : ℤ) :
    ct (tail Y c i) (twist p) = extract (exp (c-Y i)) p - stepOne i * p 0 := by
  rw [ct_swap]
  refine (ct_sum (twist_sum hp) (tail_sum hr hi i)).unique ?_
  exact ((extract_sum (exp_pos _) hp).sub
    (hasSum_ite_eq (0:ℤ) (stepOne i*p 0))).congr_fun fun k => by
      rw [mul_comm, factor_at hr hi]

end Mixed

end
end HeatKernel.FirstFoot
