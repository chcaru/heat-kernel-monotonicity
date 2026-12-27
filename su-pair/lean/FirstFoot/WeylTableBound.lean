/-
A crude exponential bound on the polynomial determinant. This
suffices for uniform convergence at every positive time.
-/
import FirstFoot.WeylPolynomial

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem step_cont : Continuous (stepMatrix (n := n)) := by
  unfold stepMatrix
  refine Continuous.add (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) continuous_const
  simp only [Function.comp_apply,zeta,oscillation]
  fun_prop

theorem polynomial_cont (hn : 0 < n) (m : Fin n → ℤ) : Continuous (polynomial hn m) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (step_cont.pow (exponentAt m i)).matrix_elem (lastNode hn) j

theorem step_bound (u : Vec n) (i j : Fin n) : ‖stepMatrix u i j‖ ≤ 2 := by
  simp only [stepMatrix,Matrix.add_apply,Matrix.diagonal_apply,Function.comp_apply,
    Matrix.of_apply]
  refine le_trans (norm_add_le _ _) ?_
  split <;> split <;> simp [zeta,norm_osc]
  norm_num

theorem power_bound (u : Vec n) (k : ℕ) (i j : Fin n) :
    ‖(stepMatrix u ^ k) i j‖ ≤ (2*n:ℝ)^k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      _ ≤ ∑ _ : Fin n, (2*n:ℝ)^k * 2 := by
        refine sum_le_sum fun l _ => ?_
        rw [norm_mul]
        exact mul_le_mul (ih _ _) (step_bound u l j) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]; ring

theorem table_bound (hn : 0 < n) (m : Fin n → ℤ) (u : Vec n) (i j : Fin n) :
    ‖table hn m u i j‖ ≤ (2*n:ℝ)^(2*height m) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (power_bound u (exponentAt m i) (lastNode hn) j).trans
    (pow_le_pow_right₀ (by linarith) (exponent_le m i))

theorem polynomial_bound (hn : 0 < n) (m : Fin n → ℤ) (u : Vec n) :
    ‖polynomial hn m u‖ ≤ (n.factorial:ℝ) * (2*n:ℝ)^(2*height m*n) := by
  rw [polynomial,Matrix.det_apply']
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ∏ _ : Fin n, (2*n:ℝ)^(2*height m) := by
      refine sum_le_sum fun p _ => ?_
      rw [norm_mul,Complex.norm_intCast,abs_unit_intCast,one_mul,norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => table_bound hn m u _ _
    _ = _ := by simp [pow_mul,Fintype.card_perm]

end
end HeatKernel.FirstFoot.Weyl
