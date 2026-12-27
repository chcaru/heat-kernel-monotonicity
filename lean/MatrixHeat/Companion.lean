/-
A polynomial character on the ambient matrix space. Use multiplication
by X modulo the characteristic polynomial, in descending degree order.
On a diagonal matrix evaluation intertwines this companion with the
matrix itself. No choice of eigenvalues enters the definition.
-/
import FirstFoot.WeylPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Gaussian RayCount Laurent Contour Sampling

variable {n : ℕ} {u : Vec n} {t : ℝ}

def companion (M : Mat n) : Mat n :=
  Matrix.of fun i j => if i.val = 0 then -M.charpoly.coeff (consecutive n j)
    else if j.val + 1 = i.val then 1 else 0

def evals (u : Vec n) : Mat n :=
  Matrix.of fun i j => zeta (u j)^(consecutive n i)

def rows (hn : 0 < n) (m : Fin n → ℤ) (M : Mat n) : Mat n :=
  Matrix.of fun i j => (companion M ^ exponentAt m i) (lastNode hn) j

def chi (hn : 0 < n) (m : Fin n → ℤ) (M : Mat n) := (rows hn m M).det

theorem companion_mul (A B : Mat n) : companion (A * B) = companion (B * A) := by
  simp only [companion,Matrix.charpoly_mul_comm A B]

theorem chi_mul (hn : 0 < n) (m : Fin n → ℤ) (A B : Mat n) :
    chi hn m (A * B) = chi hn m (B * A) := by
  simp only [chi,rows,companion_mul A B]

theorem evals_det (u : Vec n) : (evals u).det = Weyl.delta u := by
  simp only [evals,zeta_power,Weyl.delta,alternant,staircase]

theorem companion_lead (u : Vec n) (j : Fin n) :
    (∑ l, -(point u).charpoly.coeff (consecutive n l) * zeta (u j)^consecutive n l) =
      zeta (u j)^n := by
  let M := point u
  let x := zeta (u j)
  have hx : M.charpoly.eval x = 0 := by
    simp only [M,point,Matrix.charpoly_diagonal,Polynomial.eval_prod,x,zeta_phase]
    exact prod_eq_zero (mem_univ j) (by simp)
  have hd : M.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hl : M.charpoly.coeff n = 1 := by
    simpa only [hd] using M.charpoly_monic.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range,hd,sum_range_succ,hl,one_mul] at hx
  let f := fun k => M.charpoly.coeff k * x^k
  simp only [neg_mul,sum_neg_distrib]
  change -(∑ l, f (consecutive n l)) = x^n
  rw [DualHeat.reverse_sum_c]
  exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans hx)

theorem companion_evals (u : Vec n) :
    companion (point u) * evals u = evals u * Matrix.diagonal (zeta ∘ u) := by
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.mul_diagonal]
  by_cases hi : i.val = 0
  · simp only [companion,Matrix.of_apply,hi,if_true,evals,Function.comp_apply,
      companion_lead,← pow_succ]
    rw [show consecutive n i + 1 = n by unfold consecutive; omega]
  let l : Fin n := ⟨i.val-1,by omega⟩
  have hl : l.val+1 = i.val := by change i.val-1+1=i.val; omega
  simp only [companion,Matrix.of_apply,if_neg hi]
  rw [sum_eq_single l,if_pos hl,one_mul]
  · simp only [evals,Matrix.of_apply,Function.comp_apply,← pow_succ]
    rw [show consecutive n l = consecutive n i + 1 by unfold consecutive; omega]
  · intro k _ hk
    rw [if_neg (by omega : ¬ k.val+1 = i.val),zero_mul]
  · simp

theorem evals_power (u : Vec n) (k : ℕ) (i j : Fin n) :
    (companion (point u) ^ k * evals u) i j = zeta (u j)^k * evals u i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc,companion_evals,← mul_assoc,Matrix.mul_diagonal,ih,pow_succ]
    simp only [Function.comp_apply]
    ring

theorem chi_clear (hn : 0 < n) (m : Fin n → ℤ) (hu : ∑ i, u i = 0) :
    chi hn m (point u) * Weyl.delta u = alternant m u := by
  have hr : rows hn m (point u) * evals u = Matrix.of fun i j =>
      oscillation (height m) (u j) * oscillation (m i) (u j) := by
    ext i j : 1
    have he : (rows hn m (point u) * evals u) i j =
        (companion (point u) ^ exponentAt m i * evals u) (lastNode hn) j := by
      simp only [rows,Matrix.mul_apply,Matrix.of_apply]
    have hz : consecutive n (lastNode hn) = 0 := by simp [consecutive,lastNode]
    rw [he,evals_power,Matrix.of_apply]
    simp only [evals,Matrix.of_apply,hz,Nat.cast_zero,add_zero,zeta_power,exponent_cast,osc_add]
  rw [chi,← evals_det,← Matrix.det_mul,hr]
  have he := Matrix.det_mul_row (fun j => oscillation (height m) (u j))
    (Matrix.of fun i j => oscillation (m i) (u j))
  rw [uniform_phase hu,one_mul] at he
  exact he

end
end HeatKernel.FirstFoot.MatrixHeat
