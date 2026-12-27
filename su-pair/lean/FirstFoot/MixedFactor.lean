/-
Alternating evaluation and change of radius for one moving factor.
-/
import FirstFoot.MixedPotential

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {X : Coeff} {t x a : ℝ}

theorem alternating (ha : a ∈ Set.Ioo 0 1) :
    HasSum (powers (-a)) (-(a/(1+a))) := by
  have hs := twist_sum (powers_sum ha).summable
  rw [twist_powers] at hs
  have h := ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr hs.hasSum).mul_left (-a)
  have he := hs.hasSum.unique ((h.add (hasSum_ite_eq (1:ℤ) (-a))).congr_fun
    (fun k => powers_step (-a) k))
  convert hs.hasSum using 1
  rw [← neg_div,div_eq_iff (show 1+a ≠ 0 from (add_pos one_pos ha.1).ne')]
  linarith only [he]

theorem tilt_sum (hr : OrderedLift m t X) (hi : Inside X x) (i : ℤ) :
    HasSum (twist (tail X x i)) (-tiltTerm X x i) := by
  have hp := alternating (odds_lt hr hi i)
  by_cases h : i ≤ 0
  · rw [tilt_neg h,tail,if_pos h,twist_back]
    simpa only [rev,odds,if_pos h,Pi.neg_apply,Equiv.neg_apply,neg_neg] using!
      ((Equiv.neg ℤ).hasSum_iff.mpr hp).neg
  rw [tilt_pos (lt_of_not_ge h),tail,if_neg h,twist_powers]
  simpa only [odds,if_neg h] using hp

theorem stretch_one (b d : ℝ) (k : ℤ) :
    exp (k*d) * powers (exp b) k = powers (exp (b+d)) k := by
  by_cases hk : 0 < k
  · rw [powers,powers,if_pos hk,if_pos hk,← exp_nat_mul,← exp_nat_mul,← exp_add,
      ← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hk.le]
    congr 1
    ring
  simp [powers,hk]

theorem stretch_tail (X : Coeff) (c x : ℝ) (i : ℤ) :
    stretch (x-c) (tail X c i) = tail X x i := by
  funext k
  by_cases hi : i ≤ 0
  · simp only [stretch,tail,odds,if_pos hi,Pi.neg_apply,rev,mul_neg]
    rw [show (k:ℝ)*(x-c) = (↑(-k) : ℝ)*(c-x) by push_cast; ring,stretch_one,
      sub_add_sub_cancel]
  simp only [stretch,tail,odds,if_neg hi]
  rw [stretch_one,show c-X i+(x-c) = x-X i by ring]

end Mixed

end
end HeatKernel.FirstFoot
