/-
From a coefficient relation to the sum of regular parts.
-/
import FirstFoot.LaurentRows

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

/-- On the first annulus take w = −exp(c) z and P = A(w)/(w A₁).
The intended series are B = P (G − G₁) and Q = P (1 + E G).
The sum is the coefficient of the product of B with −E log P. -/
structure Relation (X : ℤ → ℝ) (c : ℝ) (B P Q : ℤ → ℝ) : Prop where
  zero : B 0 = 0
  test : Summable B
  deriv : Summable (D B)
  base : Summable P
  minor : Summable Q
  coefficients : ∀ k, HasSum (fun i => conv (tail X c i) B k) (Q k-P k-D B k)

variable {n : ℕ} {T c : ℝ} {X g B P Q : ℤ → ℝ}

namespace Relation

variable (h : Relation X c B P Q)
include h

theorem total : HasSum (weight X c B) (P 0-Q 0) := by
  have hs := (h.coefficients 0).neg
  rw [D,Int.cast_zero,zero_mul,sub_zero,neg_sub] at hs
  exact hs

theorem test_row (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) (i : ℤ) :
    HasSum (fun j => ct (tail X c i) (conv (tail X c j) B))
      (ct (tail X c i) Q - ct (tail X c i) P - ct (tail X c i) (D B)) := by
  have ha := tail_sum hr hi i
  have hf : Family (tail X c) := all_sum hr ht hi
  have hh := (hf.right h.test).test_sum ha h.coefficients
  have he := ((ct_sum ha h.minor).sub (ct_sum ha h.base)).sub (ct_sum ha h.deriv)
  have hu := (ct_sum ha ((h.minor.sub h.base).sub h.deriv)).unique
    (he.congr_fun (fun k => by ring))
  rw [← hu]
  exact hh

theorem test_value (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) (i : ℤ) :
    ct (tail X c i) Q - ct (tail X c i) P =
      (∑' j, cross X (weight X c B) (i,j)) + side i * weight X c B i := by
  have hs := (cross_sum hr ht hi h.test h.zero).prod_factor i
  have hu := (h.test_row hr ht hi i).unique
    ((hs.hasSum.add (hasSum_ite_eq i (side i * weight X c B i -
        ct (tail X c i) (D B)))).congr_fun (fun j => by
      by_cases he : j = i
      · subst j
        rw [self_test hr hi h.test h.deriv]
        simp [cross,coeff_self]
      rw [if_neg he,add_zero,pair_test hr hi h.test h.zero (Ne.symm he)]
      rfl))
  linarith only [hu]

theorem regular (hr : PeriodRow n T X) (ht : 0 < T) (hi : Inside X c)
    (hg : Field signedBose X (correction g)) {p q : ℝ}
    (hp : HasSum (fun i => ct (tail X c i) P) p)
    (hq : HasSum (fun i => ct (tail X c i) Q) q) :
    HasSum (fun i => weight X c B i * (g i - 1)) ((q-p)/2) := by
  have hs := cross_sum hr.toOrderedLift ht hi h.test h.zero
  have ha := split_total hr hg h.total.summable hs
  have hh := (hq.sub hp).sub (hs.hasSum.prod_fiberwise fun i => (hs.prod_factor i).hasSum)
  have hv := ha.add (hh.div_const 2)
  rw [show (∑' z, cross X (weight X c B) z)/2 +
    (q-p-(∑' z, cross X (weight X c B) z))/2 = (q-p)/2 by ring] at hv
  refine hv.congr_fun fun i => ?_
  rw [h.test_value hr.toOrderedLift ht hi]
  ring

end Relation
end Laurent

end
end HeatKernel.FirstFoot
