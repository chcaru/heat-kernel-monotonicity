/-
Both real off-diagonal second derivatives of a smooth class function
equal the same cotangent multiple of a first angular derivative.
-/
import FirstFoot.GeometricAngles
import FirstFoot.GeometricPair

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

variable {i j : Fin n} {K : SU n → ℝ} {F : Mat n → ℂ}

theorem generator_unit (i : Fin n) :
    generator (unit i) = Matrix.single i i (2*π*I) := by
  rw [generator,← Matrix.diagonal_single]
  congr 1
  funext j
  by_cases h : j = i
  · simp [unit,h]
  simp [unit,Pi.single_eq_of_ne h]

theorem generator_diff (v w : Vec n) : generator (v-w) = generator v - generator w := by
  rw [generator,generator,generator,Matrix.diagonal_sub]
  congr 1
  funext i
  simp [sub_mul]

theorem angular_accel (u : Vec n) (hij : i ≠ j) (h : ¬ Lattice.wall (u i-u j))
    {c : ℂ} (hc : c * conj c = 1) :
    point u * rotation i j c * rotation i j c -
      bracket (matching u i j c) (point u * rotation i j c) =
      drift (u i) (u j) • (point u * generator (unit i - unit j)) := by
  rw [pair_acceleration u hij h hc,generator_diff,generator_unit,generator_unit,mul_sub,
    point_left,point_left,smul_sub,Matrix.smul_single,Matrix.smul_single,diagPair,
    sub_eq_add_neg,Matrix.single_neg,Complex.real_smul,Complex.real_smul]
  congr 2 <;> ring

theorem rotation_square (b : Fin n) (hF : Extension K F) (x : Vec n)
    (hij : i ≠ j) (h : ¬ Lattice.wall (chart b x i-chart b x j))
    {c : ℂ} (hc : c * conj c = 1) :
    square F (point (chart b x)) (rotation i j c) =
      (drift (chart b x i) (chart b x j):ℂ) *
        (direction (unit i) (angular b F) x - direction (unit j) (angular b F) x) := by
  have hm : star (matching (chart b x) i j c) = -matching (chart b x) i j c := off_skew _ _ _
  rw [hF.square_by_bracket (point_special (chart_sum b x)) hm (matched_velocity _ _ _ _ h),
    angular_accel _ hij h hc,map_smul,Complex.real_smul,← direction_add,
    direction_angular b hF.smooth,chart_difference]

end
end HeatKernel.FirstFoot.Geometric
