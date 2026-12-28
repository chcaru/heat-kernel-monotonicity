/-
Triangular jet transformations and the factorial normalization.
-/
import ClassicalGroups.JetEntry

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem index_rev (i : Fin n) : consecutive n i = i.rev.val := by
  rw [Fin.val_rev,consecutive];omega

theorem index_lt (i : Fin n) : consecutive n i < n := by rw [index_rev]; exact i.rev.isLt

theorem index_inj : Function.Injective (consecutive n) := by
  intro i j h
  rw [index_rev,index_rev] at h
  exact Fin.rev_involutive.injective (Fin.ext h)

def transform (n : ℕ) (T : ℝ) := Matrix.of fun i j => U T (consecutive n i) (consecutive n j)

theorem transform_det (n : ℕ) (T : ℝ) :
    (transform n T).det = (∏ i ∈ range n, (i.factorial:ℝ))⁻¹ := by
  rw [Matrix.det_of_lowerTriangular]
  · simp only [transform,Matrix.of_apply,U_diag,prod_inv_distrib,index_rev]
    rw [← Fin.prod_univ_eq_prod_range]
    exact congrArg Inv.inv (Equiv.prod_comp Fin.revPerm (fun i : Fin n => (i.val.factorial : ℝ)))
  intro i j hij
  change i.val < j.val at hij
  simp only [transform,Matrix.of_apply]
  exact U_lower (by unfold consecutive;omega) T

theorem column_series {q : ℕ} (hq : q < n) (r : ℕ) (ht : 0 < T) (x : ℝ) :
    HasSum (fun k : ℤ => exp (k*x + -T*k^2) * B q r (k:ℝ) T)
      (∑ i : Fin n, pureColumn 0 0 T x (consecutive n i) r * U T (consecutive n i) q) := by
  have H := hasSum_sum (s := range n) (fun l _ =>
    (entry_sum 0 l r ht 0 x).mul_right (U T l q))
  rw [reverse_sum (fun l => pureColumn 0 0 T x l r * U T l q)]
  refine H.congr_fun fun k => ?_
  rw [exp_add,mul_assoc,B_entry hq,mul_sum]
  simp [weight,wave,mul_assoc]

def jets {K : Type*} [_root_.Field K] (v : Fin n → ℤ) (z : K) :=
  Matrix.of fun i j => B (consecutive n j) (consecutive n i) (v j:K) z

def cost (v : Fin n → ℤ) := ∑ i, (v i:ℝ)^2

theorem complete_zero (n : ℕ) : Complete (consecutive n) 0 := by
  intro i k hk
  have h := index_lt i
  refine ⟨(⟨k, by omega⟩ : Fin n).rev,rfl,?_⟩
  simp [index_rev]


theorem lift_series (n : ℕ) (ht : 0 < T) (x : ℝ) :
    HasSum (fun v : Fin n → ℤ => exp ((∑ i, v i:ℤ)*x) *
      (exp (-T*cost v) * (jets v T).det))
      (Weyl.momentDet T (0:Vec n) x * (∏ i ∈ range n, (i.factorial:ℝ))⁻¹) := by
  rw [Weyl.momentDet,show orders (0:Vec n) = consecutive n from orders_const 0,
    Lattice.strip 0 (complete_zero n),← transform_det n T,← Matrix.det_mul]
  refine (Lattice.expand (a := fun i j k =>
    exp (k*x + -T*k^2) * B (consecutive n j) (consecutive n i) (k:ℝ) T)
    (fun i j => column_series (index_lt j) (consecutive n i) ht x)).congr_fun fun v => ?_
  have h := Matrix.det_mul_row (fun i => exp (v i*x + -T*(v i:ℝ)^2)) (jets v T)
  rw [← exp_sum,sum_add_distrib,← sum_mul,← mul_sum,exp_add,mul_assoc,← Int.cast_sum] at h
  exact h.symm
end
end HeatKernel.FirstFoot.ShortTime
