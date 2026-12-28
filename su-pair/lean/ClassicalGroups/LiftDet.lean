/-
The determinant of the first rows of functions of the companion
matrix gives the alternant quotient, even at repeated nodes.
-/
import ClassicalGroups.Companion

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


variable {r : ℕ} {f : Coord r → ℝ} [NeZero r]

def topRow (A : AlgebraOp r) (j : Fin r) := A (Pi.single j 1) 0

def collect (A : Fin r → AlgebraOp r) := (Matrix.of fun i j => topRow (A i) j).det

theorem collect_all : ContDiff ℝ ⊤ (@collect r _) := by
  unfold collect
  simp only [Matrix.det_apply,Matrix.of_apply,topRow,Units.smul_def,zsmul_eq_mul]
  fun_prop

theorem collect_smooth : ContDiff ℝ 2 (@collect r _) :=
  collect_all.of_le le_top

theorem topRow_eval (A : AlgebraOp r) (v : Coord r) :
    ∑ j, topRow A j * v j = A v 0 := by
  conv_rhs => rw [← expand_vector v,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]; rfl

theorem collect_interpolate (A : Fin r → AlgebraOp r) (x : Coord r) (M : Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ i j, A i (monomials r (x j)) = M i j • monomials r (x j)) :
    delta x * collect A = M.det := by
  rw [delta,collect,mul_comm,← Matrix.det_transpose (Matrix.vandermonde x),← Matrix.det_mul]
  congr 1
  ext i j
  change ∑ l, topRow (A i) l * monomials r (x j) l = M i j
  rw [topRow_eval,h]
  simp [monomials]

omit [NeZero r] in
theorem sums_cont : Continuous (sums (r := r) r) := by unfold sums pS; fun_prop

theorem collect_eq (hf : Continuous f) (A : Coord r → Fin r → AlgebraOp r) (ha : Continuous A)
    (d : ℝ) (N : Coord r → Matrix (Fin r) (Fin r) ℝ)
    (e : ∀ x, delta x * f x = d * (N x).det)
    (h : ∀ x i j, A (sums r x) i (monomials r (x j)) = N x i j • monomials r (x j)) (x : Coord r) :
    d * collect (A (sums r x)) = f x := by
  apply extend_distinct (f := fun x => d * collect (A (sums r x)))
    (continuous_const.mul ((collect_smooth (r := r)).continuous.comp (ha.comp sums_cont))) hf ?_ x
  intro y hy
  apply mul_left_cancel₀ (show delta y ≠ 0 from Matrix.det_vandermonde_ne_zero_iff.mpr hy)
  rw [e,mul_left_comm,collect_interpolate _ _ _ (h y)]

theorem collect_profile (hf : Continuous f) (A : Coord r → Fin r → AlgebraOp r)
    (ha : ContDiff ℝ 2 A) (d : ℝ) (N : Coord r → Matrix (Fin r) (Fin r) ℝ)
    (e : ∀ x, delta x * f x = d * (N x).det)
    (h : ∀ x i j, A (sums r x) i (monomials r (x j)) = N x i j • monomials r (x j)) :
    Profile f :=
  ⟨r,fun y => d * collect (A y),contDiff_const.mul (collect_smooth.comp ha),
    collect_eq hf A ha.continuous d N e h⟩
end Polar
end
end HeatKernel.ClassicalGroups
