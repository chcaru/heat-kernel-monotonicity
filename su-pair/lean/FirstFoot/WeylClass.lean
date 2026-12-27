/-
The chart of a continuous class function is continuous, periodic
on traceless lists and invariant under permutations.
-/
import FirstFoot.WeylUniqueness
import Mathlib.LinearAlgebra.Matrix.Permutation

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns Matrix

def ClassFunction (F : SU n → ℝ) : Prop :=
  ∀ g h : SU n, ∀ U : unitary (Mat n),
    g.val * (U : Mat n) = (U : Mat n) * h.val → F g = F h

theorem groupPoint_cont (b : Fin n) : Continuous (groupPoint b) := by
  apply Continuous.subtype_mk
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,Turns.phase]
  have hx := (continuous_apply i).comp (chart_cont b)
  exact ((Complex.continuous_ofReal.comp hx).mul continuous_const).cexp

theorem chart_fixed (b : Fin n) (hu : ∑ i, u i = 0) : chart b u = u := by
  funext i
  simp [chart,hu]

theorem groupPoint_phase (b : Fin n) {v : Vec n} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (h : ∀ i, zeta (u i) = zeta (v i)) : groupPoint b u = groupPoint b v := by
  apply Subtype.ext
  change point (chart b u) = point (chart b v)
  rw [chart_fixed b hu,chart_fixed b hv,point,point]
  congr 1
  funext i
  simpa only [Function.comp_apply,zeta_phase] using h i

theorem perm_unitary (p : Equiv.Perm (Fin n)) :
    p.permMatrix ℂ ∈ unitary (Mat n) := by
  constructor <;>
    rw [star_eq_conjTranspose,conjTranspose_permMatrix,← permMatrix_mul] <;>
    simp [permMatrix_one]

theorem point_perm (u : Vec n) (p : Equiv.Perm (Fin n)) :
    point (u ∘ p) * p.permMatrix ℂ = p.permMatrix ℂ * point u := by
  rw [Equiv.Perm.permMatrix,PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul]
  ext i j : 1
  simp only [submatrix_apply,id_eq,point,diagonal_apply,Function.comp_apply,
    ← Equiv.apply_eq_iff_eq_symm_apply]

theorem class_perm (b : Fin n) {F : SU n → ℝ} (hf : ClassFunction F)
    (hu : ∑ i, u i = 0) (p : Equiv.Perm (Fin n)) :
    F (groupPoint b (u ∘ p)) = F (groupPoint b u) := by
  have he : ∑ i, (u ∘ p) i = 0 := (Equiv.sum_comp p u).trans hu
  apply hf _ _ ⟨_,perm_unitary p⟩
  change point (chart b (u ∘ p)) * p.permMatrix ℂ = p.permMatrix ℂ * point (chart b u)
  rw [chart_fixed b he,chart_fixed b hu,point_perm]

end
end HeatKernel.FirstFoot.Weyl
