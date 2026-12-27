/-
The weights and the second-order identity on a test series.
-/
import FirstFoot.LaurentPartial
import FirstFoot.LaurentFamily

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def weight (X : ℤ → ℝ) (c : ℝ) (B : ℤ → ℝ) (i : ℤ) := -ct (tail X c i) B

variable {X g B : ℤ → ℝ} {n : ℕ} {T c : ℝ}

theorem weights_sum (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) (hb : Summable B) :
    Summable (weight X c B) :=
  (Family.test (F := tail X c) (all_sum hr ht hi) hb).neg

theorem pair_test (hr : OrderedLift n T X) (hi : Inside X c)
    (hb : Summable B) (hz : B 0 = 0) {i j : ℤ} (hij : i ≠ j) :
    ct (tail X c i) (conv (tail X c j) B) =
      weight X c B i * coeff X i j + weight X c B j * coeff X j i := by
  have ha := tail_sum hr hi i
  have hd := tail_sum hr hi j
  rw [← ct_assoc ha hd hb]
  refine (ct_sum (conv_summable ha hd) hb).unique ?_
  refine ((((ct_sum ha hb).neg.mul_right (coeff X i j)).add
    ((ct_sum hd hb).neg.mul_right (coeff X j i)))).congr_fun fun k => ?_
  by_cases hk : k = 0
  · simp [hk,hz]
  rw [partial_fraction hr hi hij hk]
  ring

theorem self_test (hr : OrderedLift n T X) (hi : Inside X c) (hb : Summable B)
    (hD : Summable (D B)) (i : ℤ) :
    ct (tail X c i) (conv (tail X c i) B) =
      side i * weight X c B i - ct (tail X c i) (D B) := by
  have ha := tail_sum hr hi i
  rw [← ct_assoc ha ha hb]
  refine (ct_sum (conv_summable ha ha) hb).unique ?_
  refine ((((ct_sum ha hb).neg.mul_left (side i)).sub (ct_sum ha hD))).congr_fun fun k => ?_
  rw [tail_square,D,D,Int.cast_neg]
  ring

def cross (X d : ℤ → ℝ) (z : ℤ × ℤ) :=
  d z.1 * coeff X z.1 z.2 + d z.2 * coeff X z.2 z.1

theorem cross_sum (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c)
    (hb : Summable B) (hz : B 0 = 0) : Summable (cross X (weight X c B)) := by
  have hs : Family (tail X c) := all_sum hr ht hi
  refine ((hs.test_pair (hs.right hb)).indicator {z | z.1 ≠ z.2}).congr fun z => ?_
  rcases z with ⟨i,j⟩
  by_cases hij : i = j
  · simp [cross,hij,coeff_self]
  simpa [Set.indicator,cross,hij] using pair_test hr hi hb hz hij
end Laurent

end
end HeatKernel.FirstFoot
