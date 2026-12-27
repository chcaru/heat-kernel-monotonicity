/-
Real bilateral convolution, including signed coefficients.
-/
import FirstFoot.Convolution

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {a b c : ℤ → ℝ}

theorem sum_prod_abs {I J : Type*} {a : I → ℝ} {b : J → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable fun z : I × J => a z.1 * b z.2 :=
  summable_norm_iff.mp (ha.norm.mul_norm hb.norm)

theorem conv_sum (ha : Summable a) (hb : Summable b) (n : ℤ) :
    HasSum (fun i => a i*b (n-i)) (conv a b n) := by
  have hi : Function.Injective (fun i : ℤ => (i,n-i)) := by
    intro j k hj
    exact congrArg Prod.fst hj
  exact ((sum_prod_abs ha hb).comp_injective hi).hasSum

theorem conv_summable (ha : Summable a) (hb : Summable b) : Summable (conv a b) :=
  (sum_diagonal (sum_prod_real ha.hasSum hb.hasSum) (conv_sum ha hb)).summable

theorem conv_comm (a b : ℤ → ℝ) : conv a b = conv b a := by
  funext n
  rw [conv,conv,← (Equiv.subLeft n).tsum_eq (fun i => b i*a (n-i))]
  simp [mul_comm]

theorem conv_assoc (ha : Summable a) (hb : Summable b) (hc : Summable c) :
    conv (conv a b) c = conv a (conv b c) := by
  funext n
  let f := fun z : ℤ × ℤ => a z.1 * (b z.2 * c (n-(z.1+z.2)))
  have hi : Function.Injective (fun z : ℤ × ℤ => (z,n-(z.1+z.2))) := by
    intro j k hj
    exact congrArg Prod.fst hj
  have hs : Summable f := by
    refine ((sum_prod_abs (sum_prod_abs ha hb) hc).comp_injective hi).congr fun z => ?_
    exact mul_assoc _ _ _
  have he : HasSum f (conv a (conv b c) n) := by
    have he : ∑' z, f z = conv a (conv b c) n := by
      rw [hs.tsum_prod]
      refine tsum_congr fun i => HasSum.tsum_eq ?_
      refine ((conv_sum hb hc (n-i)).mul_left (a i)).congr_fun fun j => ?_
      simp only [f,sub_add_eq_sub_sub]
    rw [← he]
    exact hs.hasSum
  refine (conv_sum (conv_summable ha hb) hc n).unique (sum_diagonal he fun k => ?_)
  refine ((conv_sum ha hb k).mul_right (c (n-k))).congr_fun fun i => ?_
  simp [f,mul_assoc]

namespace IntegerLaw

variable (p q r : IntegerLaw)

theorem ext_mass {s t : IntegerLaw} (h : ∀ j, s.mass j = t.mass j) : s = t := by
  cases s
  cases t
  congr
  exact funext h

theorem plus_swap : p.plus q = q.plus p := ext_mass (p.plus_comm q)

theorem plus_assoc : (p.plus q).plus r = p.plus (q.plus r) :=
  ext_mass (congrFun (conv_assoc p.probability.summable q.probability.summable
    r.probability.summable))

theorem plus_left_comm : p.plus (q.plus r) = q.plus (p.plus r) := by
  rw [← plus_assoc,plus_swap p q,plus_assoc]

theorem point_plus : point.plus p = p := by
  refine ext_mass fun j => (point.plus_sum p j).unique ?_
  refine (hasSum_ite_eq (0:ℤ) (p.mass j)).congr_fun fun i => ?_
  by_cases hi : i = 0 <;> simp [point,hi]

theorem plus_point : p.plus point = p := by rw [plus_swap,point_plus]

end IntegerLaw

end
end HeatKernel.FirstFoot
