/-
The off-block space and explicit real coordinates for the normal projection.
-/
import ClassicalGroups.MiddleRotation

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

def normal (a b c d : ℝ) := a • A + b • B + c • C + d • D

def alpha (X : Mat 3) := ((X 0 0).im - (X 2 2).im)/2
def beta (X : Mat 3) := -(X 1 1).im/2
def gamma (X : Mat 3) := (X 0 2).re
def delta (X : Mat 3) := (X 0 2).im

def block (X : Mat 3) := normal (alpha X) (beta X) (gamma X) (delta X)

theorem normal_tangent (a b c d : ℝ) : Tangent (normal a b c d) := by
  let L := MetricHeat.directions 3
  exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem a tangent_A) (L.smul_mem b tangent_B))
    (L.smul_mem c tangent_C)) (L.smul_mem d tangent_D)

theorem normal_cent (a b c d : ℝ) : centralizes P0 (normal a b c d) := by
  simp only [centralizes,normal,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    show A * P0.val = P0.val * A from cent_A,show B * P0.val = P0.val * B from cent_B,
    show C * P0.val = P0.val * C from cent_C,show D * P0.val = P0.val * D from cent_D]

theorem tangent_block (X : Mat 3) : Tangent (block X) := normal_tangent _ _ _ _
theorem cent_block (X : Mat 3) : centralizes P0 (block X) := normal_cent _ _ _ _

theorem off_entries :
    off P0 X ↔ X 0 0 = 0 ∧ X 1 1 = 0 ∧ X 2 2 = 0 ∧ X 0 2 = 0 ∧ X 2 0 = 0 := by
  rw [off,middle]
  constructor
  · intro h
    have hh (i j : Fin 3) := congrArg (fun M : Mat 3 => M i j) h
    have h0 (i j : Fin 3) (e : X i j = -X i j) : X i j = 0 :=
      by linear_combination (1/2)*e
    refine ⟨h0 _ _ ?_,h0 _ _ ?_,h0 _ _ ?_,h0 _ _ ?_,h0 _ _ ?_⟩
    · simpa [Matrix.mul_diagonal,Matrix.diagonal_mul] using (hh 0 0).symm
    · simpa [Matrix.mul_diagonal,Matrix.diagonal_mul] using hh 1 1
    · simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.cons_val_two] using (hh 2 2).symm
    · simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.cons_val_two] using (hh 0 2).symm
    · simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.cons_val_two] using (hh 2 0).symm
  rintro ⟨a,b,c,d,e⟩
  change X ⟨2,by decide⟩ ⟨2,by decide⟩ = 0 at c
  change X 0 ⟨2,by decide⟩ = 0 at d
  change X ⟨2,by decide⟩ 0 = 0 at e
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [a,b,c,d,e]

theorem off_block (hx : Tangent X) : off P0 (X-block X) := by
  rw [off_entries]
  have ht := hx.sum
  rw [Fin.sum_univ_three] at ht
  have he : Tangent (X - block X) := (MetricHeat.directions 3).sub_mem hx (tangent_block _)
  have h0 : (X - block X) 0 2 = 0 := by
    apply Complex.ext <;> norm_num [block,normal,matrix_A,matrix_B,C,D,gamma,delta,
      Matrix.cons_val_two,Matrix.diagonal_apply,show (0:Fin 3) ≠ 2 by decide]
  refine ⟨?_,?_,?_,h0,by rw [he.entry,h0]; simp⟩
  all_goals
    refine Complex.ext (by rw [he.diag,Complex.zero_re]) ?_
    norm_num [block,normal,matrix_A,matrix_B,C,D,alpha,beta,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail] <;> linarith
end
end HeatKernel.FirstFoot.Triangle
