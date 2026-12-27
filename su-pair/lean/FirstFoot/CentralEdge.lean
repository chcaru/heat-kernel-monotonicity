/-
Exact density on the consecutive central edges of SU(m+1).
The distinguished coordinate is placed first.
-/
import FirstFoot.CentralCoefficient
import FirstFoot.WeylSolution
import FirstFoot.PhysicalTime

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Central
noncomputable section

open ThetaRows Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {m : ℕ} {j : ℤ} {D T t : ℝ}

open Turns SignedChange

def edge (m : ℕ) (j : ℤ) (D : ℝ) : SU (m+1) :=
  ⟨point (-(turns m j D)),point_special (by simp [sum_neg_distrib,trace])⟩

theorem diagonal (m : ℕ) (j : ℤ) (D : ℝ) :
    (edge m j D).val = Matrix.diagonal (Fin.cons (Turns.phase (center m j D-D))
      fun _ : Fin m => Turns.phase (center m j D)) := by
  change point (-(turns m j D)) = _
  rw [point]
  congr 1
  funext i
  cases i using Fin.cases
  · simp only [Function.comp_apply,Pi.neg_apply,turns,Fin.cons_zero,same_phase]
    exact ⟨-j,by rw [Int.cast_neg]; ring⟩
  · simp [turns]

theorem foot (hm : 0 < m) (j : ℤ) :
    (edge m j ((j:ℝ)/m)).val = Matrix.diagonal
      (Fin.cons (1:ℂ) fun _ : Fin m => Turns.phase ((j:ℝ)/m)) := by
  have he : center m j ((j:ℝ)/m) = (j:ℝ)/m := by
    unfold center
    field_simp
  rw [diagonal,he,sub_self]
  simp [Turns.phase]

def multiplier (m : ℕ) (t : ℝ) :=
  (Lattice.constant m * Turns.scale (m+1) (π^2/t))⁻¹

theorem multiplier_pos (m : ℕ) (ht : 0 < t) : 0 < multiplier m t :=
  inv_pos.mpr (mul_pos (Lattice.constant_pos m) (Turns.scale_pos (by omega) (by positivity)))

theorem density_edge (m : ℕ) (j : ℤ) (ht : 0 < t) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    Weyl.density t (edge m j D) = multiplier m t * rawZ m j (π^2/t) D := by
  have hc : Coordinates (edge m j D).val (-(turns m j D)) :=
    ⟨by simp [sum_neg_distrib,trace],1,by simp [edge]⟩
  rw [Weyl.density_eq (by omega) ht,Turns.value_eq _ _ hc,inversion,
    wrapped m j hD (by positivity),multiplier,← div_mul_eq_div_div,mul_comm _ (rawZ _ _ _ _),
    div_eq_mul_inv]

theorem density_edge_pos (hm : 0 < m) (j : ℤ) (ht : 0 < t) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    0 < Weyl.density t (edge m j D) := by
  rw [density_edge m j ht hD]
  exact mul_pos (multiplier_pos m ht) (rawZ_pos hm hD (by positivity) j)

end
end HeatKernel.FirstFoot.Central
