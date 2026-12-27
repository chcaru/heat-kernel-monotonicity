/-
Pinning makes the lower and the upper coefficient tests agree.
-/
import FirstFoot.LaurentAt
import FirstFoot.Pinned

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def below (f : ℤ → ℝ) (k : ℤ) := if k ≤ 0 then f k else 0

theorem below_sum {f : ℤ → ℝ} (h : Summable f) : Summable (below f) := by
  refine (h.indicator (Set.Iic 0)).congr fun k => ?_
  simp [below,Set.indicator]

theorem cut_lower {x : ℝ} (hx : exp (-x) ≤ 1) (f : ℤ → ℝ) (k : ℤ) :
    f k * cut (exp (-x)) k = below (atRadius x f) k := by
  rw [cut,if_pos hx,below]
  split
  next hk =>
    rw [← neg_one_mul (exp (-x)),mul_pow,← exp_nat_mul,atRadius,twist,stretch,
      show (-k).toNat = k.natAbs by omega,← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,
      abs_of_nonpos hk,Int.cast_neg,neg_mul_neg]
    ring
  ring

theorem cut_upper {x : ℝ} (hx : ¬exp (-x) ≤ 1) (f : ℤ → ℝ) (k : ℤ) :
    f k * cut (exp (-x)) k = below (atRadius x f) k - atRadius x f k := by
  rw [cut,if_neg hx,below]
  rcases le_or_gt k 0 with hk|hk
  · rw [if_neg hk.not_gt,if_pos hk]
    ring
  rw [if_pos hk,if_neg hk.not_ge,inv_neg,exp_neg,inv_inv,
    ← neg_one_mul (exp x),mul_pow,← exp_nat_mul,atRadius,twist,stretch,
    show k.toNat = k.natAbs by omega,← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,
    abs_of_nonneg hk.le]
  ring

theorem extract_zero {x : ℝ} {f : ℤ → ℝ} (he : Evaluates x f 0) :
    extract (exp (-x)) f = ∑' k, below (atRadius x f) k := by
  by_cases hx : exp (-x) ≤ 1
  · exact tsum_congr (cut_lower hx f)
  have hs : HasSum (atRadius x f) 0 := he
  have h := (below_sum hs.summable).hasSum.sub hs
  rw [sub_zero] at h
  exact (h.congr_fun (cut_upper hx f)).tsum_eq

theorem Evaluates.numerator_zero {x u h v w : ℝ} {P B : ℤ → ℝ} (hu : 0 < u)
    (hp : Evaluates x P u) (hdp : Evaluates x (D P) (u*h))
    (hb : Evaluates x B v) (hdb : Evaluates x (D B) w)
    (hw : Evaluates x (wronskian P B) 0) :
    u + w - h*v = 0 ∧ Evaluates x (numerator P B h) 0 := by
  have hc : u*u+u*w-u*h*v = 0 :=
    (((hp.mul hp).plus (hp.mul hdb)).minus (hdp.mul hb)).unique hw
  have hz : u + w - h*v = 0 := by
    apply mul_left_cancel₀ hu.ne'
    linarith only [hc]
  have hs := (hp.plus hdb).minus (hb.scale h)
  rw [hz] at hs
  exact ⟨hz,hs⟩
end Laurent

end
end HeatKernel.FirstFoot
