/-
Pairing a quadratic test with its reverse gives an energy inequality.
-/
import ClassicalGroups.QuadraticMove

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem pay_sum (ht : 0 < t) (d e : ℝ) (i : Fin n) :
    Summable (fun m : Label n => payment 1 d e t m i) := by
  refine (paid i ht 2 0 (d^2+|e|)).summable.of_norm_bounded fun m => ?_
  have h (j : Fin n) : 0 ≤ payment 2 0 (d^2+|e|) t m j := by
    rw [payment,polynomial,zero_mul,add_zero]
    exact mul_nonneg (joint_pos _ _ _) (by positivity)
  refine le_trans ?_ (single_le_sum (f := payment 2 0 (d^2+|e|) t m)
    (fun j _ => h j) (mem_univ i))
  rw [norm_eq_abs,payment,payment,abs_mul,abs_of_nonneg (joint_pos _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (joint_pos _ _ _)
  rw [polynomial,polynomial,abs_le]
  constructor <;> nlinarith [le_abs_self e,neg_le_abs e,sq_nonneg (d+change m.val i),
    sq_nonneg (d-change m.val i)]

def Valid (t : ℝ) (f : ℝ → ℝ) :=
  ∀ z, 0 ≤ z → 0 ≤ f z + exp (-t*z)*f (-z)

theorem Valid.full {f : ℝ → ℝ} (h : Valid t f) (z : ℝ) :
    0 ≤ f z + exp (-t*z)*f (-z) := by
  rcases le_total 0 z with he|he
  · exact h z he
  have hi := mul_nonneg (exp_pos (-t*z)).le (h (-z) (neg_nonneg.mpr he))
  rw [neg_neg,mul_add,← mul_assoc,← exp_add,show -t*z + -t*(-z) = 0 by ring,
    exp_zero,one_mul,add_comm] at hi
  exact hi

theorem payment_nonneg (ht : 0 < t) {d e : ℝ} (h : Valid t (polynomial 1 d e)) (i : Fin n) :
    0 ≤ ∑' m : Label n, payment 1 d e t m i := by
  let f := fun m : Label n => payment 1 d e t m i
  let σ := (involution i).toPerm _
  have hs : Summable f := pay_sum ht d e i
  have he : 0 ≤ ∑' m, (f m + f (σ m)) := by
    refine tsum_nonneg fun m => ?_
    change 0 ≤ payment 1 d e t m i + payment 1 d e t (backward m i) i
    rw [payment,payment,joint_balance,reversed,mul_assoc (joint t m i),← mul_add]
    exact mul_nonneg (joint_pos _ _ _) (h.full _)
  have hσ : Summable (fun m => f (σ m)) := hs.comp_injective σ.injective
  rw [hs.tsum_add hσ,σ.tsum_eq f] at he
  exact nonneg_of_mul_nonneg_left (show (0:ℝ) ≤ (∑' m, f m) * 2 by linarith) (by norm_num)

theorem criterion (b : Fin n) (ht : 0 < t) {d e : ℝ} (h : Valid t (polynomial 1 d e)) :
    0 ≤ 4*Middle.energy n t + n*polynomial 1 d e (first n) := by
  have he := (paid b ht 1 d e).tsum_eq
  rw [Summable.tsum_finsetSum (fun i _ => pay_sum ht d e i)] at he
  have hh := sum_nonneg (s := univ) (fun i _ => payment_nonneg ht h (n := n) i)
  rw [he] at hh
  have hp : 0 < Middle.pole n t := MatrixHeat.density_pos (Fin.pos b) ht _
  rw [Middle.energy,← mul_div_assoc,div_add' _ _ _ hp.ne']
  exact div_nonneg (by linarith) hp.le
end
end HeatKernel.FirstFoot.Moves
