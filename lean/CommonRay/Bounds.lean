/-
Summable majorant for all logarithms, with arbitrary base turns
and all confluent derivative orders. The exponential factor keeps
the full squared norm of the shifted lift.
-/
import MatrixHeat.LiftEstimate

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

def guardTerm (x : ℝ) : ℕ → ℕ → ℤ → ℝ
  | 0, k, j => |Lattice.entry 1 (j+x) 0 k|
  | r+1, k, j => k * guardTerm x r (k-1) j + 2 * guardTerm x r (k+1) j

theorem guardTerm_nonneg (x : ℝ) (r k : ℕ) (j : ℤ) : 0 ≤ guardTerm x r k j := by
  induction r generalizing k with
  | zero => exact abs_nonneg _
  | succ r ih =>
    rw [guardTerm]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _)) (mul_nonneg zero_le_two (ih _))

theorem guardTerm_sum (x : ℝ) (r k : ℕ) : Summable (guardTerm x r k) := by
  induction r generalizing k with
  | zero =>
    refine (unweighted 0 k zero_lt_one x).summable.abs.congr fun j => ?_
    rw [guardTerm]
  | succ r ih =>
    exact ((ih (k-1)).mul_left (k:ℝ)).add ((ih (k+1)).mul_left 2)

theorem guard_bound (x : ℝ) {T : ℝ} (ht : 1 ≤ T) (r k : ℕ) (j : ℤ) :
    |Lattice.entry T (j+x) r k| ≤ T^r * exp ((1-T)*(j+x)^2) * guardTerm x r k j := by
  have ht' : 0 < T := zero_lt_one.trans_le ht
  induction r generalizing k with
  | zero =>
    simp only [Lattice.entry,guardTerm,abs_mul,abs_of_pos (exp_pos _),pow_zero,one_mul]
    rw [mul_left_comm,← exp_add]
    exact le_of_eq (by ring_nf)
  | succ r ih =>
    rw [entry_step,guardTerm]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos (show 0 < 2*T by positivity)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (k-1)) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (ih (k+1)) (by positivity))).trans ?_
    rw [mul_add]
    apply add_le_add
    · have hm := pow_le_pow_right₀ ht (Nat.le_succ r)
      rw [mul_left_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
        (mul_nonneg (Nat.cast_nonneg _) (guardTerm_nonneg _ _ _ _))
    · exact le_of_eq (by rw [pow_succ]; ring)

def table (u : Vec n) (r : Orders n) (v : Fin n → ℤ) : ℝ :=
  ∑ p : Equiv.Perm (Fin n), |((Equiv.Perm.sign p:ℤ):ℝ)| *
    ∏ i, guardTerm (u i) (r i) (consecutive n (p i)) (v i)

theorem table_sum (u : Vec n) (r : Orders n) : Summable (table u r) := by
  unfold table
  apply summable_sum
  intro p _
  have hs := independent (f := fun i => guardTerm (u i) (r i) (consecutive n (p i)))
    (fun i => (guardTerm_sum (u i) (r i) (consecutive n (p i))).hasSum)
  exact hs.summable.mul_left _

theorem table_nonneg (u : Vec n) (r : Orders n) (v : Fin n → ℤ) : 0 ≤ table u r v :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (prod_nonneg (fun _ _ => guardTerm_nonneg _ _ _ _))

theorem table_bound (u : Vec n) (r : Orders n) {T : ℝ} (ht : 1 ≤ T) (v : Fin n → ℤ) :
    |lifted r T u v| ≤
      (T^(∑ i, r i) * exp ((1-T)*Radial.normSq (move u v))) * table u r v := by
  unfold lifted table
  rw [Matrix.det_apply',mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul,Finset.abs_prod,mul_left_comm _ |((Equiv.Perm.sign p:ℤ):ℝ)|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi := prod_le_prod (s := univ)
    (fun i _ => abs_nonneg (Lattice.entry T (v i + u i) (r i) (consecutive n (p i))))
    (fun i _ => guard_bound (u i) ht (r i) (consecutive n (p i)) (v i))
  simpa only [Matrix.of_apply,prod_mul_distrib,← Real.exp_sum,
    ← Finset.mul_sum,prod_pow_eq_pow_sum,Radial.normSq,move,add_comm] using hi

end
end HeatKernel.FirstFoot.CommonRay
