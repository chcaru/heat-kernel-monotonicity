/-
The exterior square is a universal two-sheeted covering. The local distance formula uses normalized trace metrics on both sides.
-/
import ClassicalGroups.OntoSix

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

theorem is_covering : IsCoveringMap project := by
  letI := MatrixHeat.su_compact (by decide : 0 < 4)
  have hq := project_cont.isClosedMap.isQuotientMap project_cont onto
  have hd : (project.ker : Set (SU 4)).Finite := by
    refine ((Set.finite_singleton minus).insert 1).subset ?_
    exact fun _ h => kernel_pair.mp h
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd.isDiscrete).isCoveringMap

theorem fiber (g : Ortho) :
    ∃ A B : SU 4, A ≠ B ∧ ∀ P : SU 4, project P = g ↔ P = A ∨ P = B := by
  obtain ⟨A,rfl⟩ := onto g
  refine ⟨A,minus*A,fun h => minus_ne (mul_right_cancel (h.symm.trans (one_mul A).symm)),
    fun P => ?_⟩
  rw [← mul_inv_eq_one,← map_inv,← map_mul,kernel_pair,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]

theorem universal :
    SimplyConnectedSpace (SU 4) ∧ Function.Surjective project ∧ IsCoveringMap project ∧
    ∀ g, ∃ A B : SU 4, A ≠ B ∧ ∀ P, project P = g ↔ P = A ∨ P = B :=
  ⟨simply_connected (by decide),onto,is_covering,fiber⟩

theorem paired_small (u : Fin 4 → ℝ) (ht : ∑ i, u i = 0) (h : cost (generator u) < π^2/2)
    (i : Fin 6) : |paired u i| ≤ π := by
  have hz : ∑ i, (paired u i)^2 ≤ 2*cost (generator u) := (square_paired ht).le
  have hh := single_le_sum (f := fun j => (paired u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith [pi_pos]
end
end HeatKernel.FirstFoot.Cover
