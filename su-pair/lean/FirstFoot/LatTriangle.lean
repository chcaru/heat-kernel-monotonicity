/-
The triangular change of moment order scales the determinant by the product of the diagonals.
-/
import FirstFoot.LatLeibniz

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ}

def tri (n : ℕ) (t b x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => change t b x (consecutive n i) (consecutive n j)

theorem tri_det (n : ℕ) (t b x : ℝ) : (tri n t b x).det = (scale t b x)^n := by
  have h : (tri n t b x).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [tri,Matrix.of_apply,change,Nat.choose_eq_zero_of_lt (by unfold consecutive; omega)]
    simp
  rw [Matrix.det_of_upperTriangular h]
  simp [tri,change]

theorem reverse_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ j, f (consecutive n j) = ∑ k ∈ range n, f k := by
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j => f j.val)]
  exact sum_congr rfl fun i _ => by simp [Fin.revPerm,consecutive]; congr 1; omega

theorem tri_column (σ r : ℕ) (w : ℤ) (ht : 0 < t) (b x u : ℝ) (i : Fin n) :
    column σ (u+b-w) t (x+2*t*b) r (consecutive n i) =
      wave σ w * ∑ j, tri n t b x i j * column σ u t x r (consecutive n j) := by
  rw [shifted_column σ r _ w ht]
  congr 1
  let g (k : ℕ) := change t b x (consecutive n i) k * column σ u t x r k
  change ∑ k ∈ range (consecutive n i+1), g k = ∑ j, g (consecutive n j)
  rw [reverse_sum]
  apply sum_subset (range_mono (by unfold consecutive; omega))
  intro j _ hj
  rw [mem_range] at hj
  simp [g,change,Nat.choose_eq_zero_of_lt (show consecutive n i < j by omega)]

end Lattice

end
end HeatKernel.FirstFoot
