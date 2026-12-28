/-
Degree two, including strict monotonicity of the value at the antipode.
-/
import ClassicalGroups.CentralMinimum

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open SmallRanks MatrixHeat

abbrev antipode := scalar (0:Fin 2) 1
abbrev short := lift (0:Fin 2) 1

theorem short_eq : short = ![-(1/2),1/2] := by
  funext i
  fin_cases i <;> norm_num [short,lift,Lattice.move]

theorem short_width : Width short := by
  refine ⟨0,fun i => ?_⟩
  rw [short_eq]
  fin_cases i <;> norm_num

theorem two_minimum (t : ℝ) (ht : 0 < t) (P : SU 2) :
    density t antipode ≤ density t P := by
  obtain ⟨B,h⟩ := MetricHeat.coordinates_exist (by decide : 0 < 2)
  obtain ⟨u,⟨hz,U,he⟩,_,hc,_⟩ := CommonRay.intrinsic (by decide) h 1 P
  have hw := forced_width (h := h) (by decide) U ((view_eq _ _).mpr he) hz hc
  simp only [inv_one,one_mul] at he
  rw [density_conjugate (by decide) ht P (diag u hz) U he]
  let r := 2*u 1
  have hr : |r| ≤ 1 := by
    have h0 := hz
    rw [Fin.sum_univ_two] at h0
    rw [abs_le]
    unfold r
    constructor <;> linarith [SmallRanks.span hw 0 1,SmallRanks.span hw 1 0]
  have hu : r • short = u := by
    have h0 := hz
    rw [Fin.sum_univ_two] at h0
    funext i
    rw [short_eq]
    fin_cases i <;> simp [r] <;> linarith
  have h1 : density t (diagonalRay short (lift_sum _ _) |r|) = density t (diag u hz) := by
    rcases le_total 0 r with h2|h2
    · simp only [abs_of_nonneg h2,diagonalRay,MatrixHeat.diag,hu]
    rw [abs_of_nonpos h2,← diag_neg (by decide) ht hz]
    simp only [diagonalRay,MatrixHeat.diag,neg_smul,hu]
  rw [← h1]
  have h2 := ordered (by decide : 2 ≤ 2) (by decide) ht (lift_sum (0:Fin 2) 1) short_width
  have h3 := h2 (lift_sum _ _) ⟨abs_nonneg r,hr⟩ ⟨zero_le_one,le_rfl⟩ hr
  simp only [one_smul] at h3
  exact h3

theorem two_growing : StrictMonoOn (fun t => density t antipode) (Set.Ioi 0) :=
  growing_minimum (by decide) _ (nonidentity (by decide) _).symm two_minimum
end
end HeatKernel.FirstFoot.Transitions
