/-
The negative-trace Laplacian written solely with second derivatives
along matrix exponentials. The diagonal basis has Gram matrix
4π²(I+11ᵀ), the two off-diagonal directions each have squared norm 2.
-/
import FirstFoot.GeometricRotation
import FirstFoot.GeometricProduct

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def diagonalPart (b : Fin n) (F : Mat n → ℂ) (M : Mat n) :=
  ((∑ i : Fin n, square F M (generator (chart b (unit i)))) -
    square F M (generator (chart b 1)) / n) / (4 * (π:ℂ)^2)

def pairPart (F : Mat n → ℂ) (M : Mat n) :=
  ∑ i, ∑ j ∈ Ioi i, (square F M (rotation i j 1) + square F M (rotation i j I)) / 2

def laplace (b : Fin n) (F : Mat n → ℂ) (M : Mat n) := diagonalPart b F M + pairPart F M

theorem along_second {f : Vec n → ℂ} (hf : ContDiff ℝ 2 f) (v x : Vec n) :
    iteratedDeriv 2 (fun s : ℝ => f (s • v + x)) 0 = second v f x := by
  have hd : deriv (fun s : ℝ => f (s • v + x)) = fun s => direction v f (s • v + x) :=
    funext fun s => (along (hf.of_le (by norm_num)) v x s).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,hd,(along (direction_smooth hf v) v x 0).deriv,
    zero_smul,zero_add,second]

theorem diagonal_square (b : Fin n) {F : Mat n → ℂ} (hf : ContDiff ℝ 2 F) (x v : Vec n) :
    square F (point (chart b x)) (generator (chart b v)) = second v (angular b F) x := by
  rw [← along_second (angular_smooth b hf),square,secondOn]
  simp only [angular,point_line]

theorem diagonal_lap (b : Fin n) {F : Mat n → ℂ} (hf : ContDiff ℝ 2 F) (x : Vec n) :
    diagonalPart b F (point (chart b x)) = lap (angular b F) x := by
  simp only [diagonalPart,lap,diagonal_square b hf]

end
end HeatKernel.FirstFoot.Geometric
