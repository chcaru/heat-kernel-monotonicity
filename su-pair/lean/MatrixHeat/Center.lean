/-
At the zero lift the matrix of derivatives is lower triangular,
with descending factorials on the diagonal. This term is independent
of the inverse heat time.
-/
import FirstFoot.WeylDensity

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem entry_step (T x : ℝ) (r k : ℕ) :
    Lattice.entry T x (r+1) k =
      k * Lattice.entry T x r (k-1) - 2*T * Lattice.entry T x r (k+1) := by
  simp [Lattice.entry,lowering,act]

theorem entry_vanish (T : ℝ) (r k : ℕ) (h : r < k) : Lattice.entry T 0 r k = 0 := by
  induction r generalizing k with
  | zero =>
    simp only [Lattice.entry,zero_pow (by omega : k ≠ 0),zero_mul]
  | succ r ih =>
    rw [entry_step,ih (k-1) (by omega),ih (k+1) (by omega),mul_zero,mul_zero,sub_zero]

theorem entry_diagonal (T : ℝ) (r : ℕ) : Lattice.entry T 0 r r = r.factorial := by
  induction r with
  | zero => simp [Lattice.entry]
  | succ r ih =>
    rw [entry_step,entry_vanish T r (r+1+1) (by omega),mul_zero,sub_zero,
      Nat.add_sub_cancel,ih,Nat.factorial_succ,Nat.cast_mul]

theorem unmoved (T : ℝ) (n : ℕ) :
    lifted (consecutive n) T 0 0 = factorials n := by
  let A := Matrix.of fun i j : Fin n => Lattice.entry T 0 (consecutive n j) (consecutive n i)
  have he : lifted (consecutive n) T 0 0 = A.det := by
    simp only [lifted,Pi.zero_apply,Int.cast_zero,zero_add,A]
  have hd : A.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    exact entry_vanish T _ _ (by unfold consecutive; omega)
  rw [he,Matrix.det_of_lowerTriangular _ hd,factorials,
    ← Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => (i.val.factorial:ℝ))]
  refine prod_congr rfl fun i _ => ?_
  simp only [A,Matrix.of_apply,entry_diagonal]
  congr 2
  simp [Fin.revPerm,consecutive]
  omega

end
end HeatKernel.FirstFoot.MatrixHeat
