/-
The polynomial and exponential factors common to all determinant
terms leave a summable bound on the full integer lattice. For a
nonzero traceless lift the squared cost is at least two.
-/
import MatrixHeat.Entry

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Lattice

variable {n : ℕ} {u : Vec n} {t : ℝ}

def major (v : Fin n → ℤ) : ℝ :=
  ∑ p : Equiv.Perm (Fin n), |((Equiv.Perm.sign p:ℤ):ℝ)| *
    ∏ i, envelope (consecutive n i) (consecutive n (p i)) (v i)

theorem major_sum (n : ℕ) : Summable (major (n := n)) := by
  unfold major
  apply summable_sum
  intro p _
  have hs := independent (f := fun i => envelope (consecutive n i) (consecutive n (p i)))
    (fun i => (envelope_sum (consecutive n i) (consecutive n (p i))).hasSum)
  exact hs.summable.mul_left _

theorem major_nonneg (v : Fin n → ℤ) : 0 ≤ major v :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (prod_nonneg (fun _ _ => envelope_nonneg _ _ _))

theorem major_bound {T : ℝ} (ht : 1 ≤ T) (v : Fin n → ℤ) :
    |lifted (consecutive n) T 0 v| ≤
      (T^degree n * exp ((1-T)*squares v)) * major v := by
  unfold lifted major
  rw [Matrix.det_apply',mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul,Finset.abs_prod,mul_left_comm _ |((Equiv.Perm.sign p:ℤ):ℝ)|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi := prod_le_prod (s := univ)
    (fun i _ => abs_nonneg (Lattice.entry T (v i:ℝ) (consecutive n i) (consecutive n (p i))))
    (fun i _ => entry_bound ht (consecutive n i) (consecutive n (p i)) (v i))
  simpa only [Matrix.of_apply,Pi.zero_apply,add_zero,prod_mul_distrib,← Real.exp_sum,
    ← Finset.mul_sum,prod_pow_eq_pow_sum,degree_sum,squares] using hi

theorem lift_cost {v : Fin n → ℤ} (hv : ∑ i, v i = 0) (hne : v ≠ 0) : 2 ≤ squares v := by
  have hu : ∃ i, 0 < v i := by
    by_contra! h
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp hv i (mem_univ i))
  have hw : ∃ i, v i < 0 := by
    by_contra! h
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hv i (mem_univ i))
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hw
  have hij : i ≠ j := fun h => (hi.trans (h.symm ▸ hj)).false
  have hs : ∑ k ∈ ({i,j} : Finset (Fin n)), (v k:ℝ)^2 ≤ squares v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hij] at hs
  have hi' : 1 ≤ (v i:ℝ) := by exact_mod_cast (show 1 ≤ v i by omega)
  have hj' : (v j:ℝ) ≤ -1 := by exact_mod_cast (show v j ≤ -1 by omega)
  nlinarith

theorem lift_bound {T : ℝ} (ht : 1 ≤ T) (v : Fiber n 0) (hne : v.val ≠ 0) :
    |lifted (consecutive n) T 0 v.val| ≤
      (T^degree n * exp ((1-T)*2)) * major v.val := by
  exact (major_bound ht _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (lift_cost v.property hne) (sub_nonpos.mpr ht))) (pow_nonneg (zero_le_one.trans ht) _))
    (major_nonneg _))

end
end HeatKernel.FirstFoot.MatrixHeat
