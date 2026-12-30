/-
Two frames represent the same oriented plane precisely up to a determinant-one orthogonal change of basis.
-/
import PolarHeat.GrassmannOrigin

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {P Q : Frame s}

lemma Stiefel.change (hq : Stiefel Q) (he : P * Pᵀ = Q * Qᵀ) : P * (Pᵀ * Q) = Q := by
  rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,show Qᵀ * Q = 1 from hq,Matrix.mul_one]

lemma Stiefel.transition (_hp : Stiefel P) (hq : Stiefel Q) (he : P * Pᵀ = Q * Qᵀ) :
    (Pᵀ * Q)ᵀ * (Pᵀ * Q) = 1 := by
  rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,hq.change he]
  exact hq

theorem same_iff (hp : Stiefel P) (hq : Stiefel Q) :
    Same P Q ↔ ∃ U : Matrix (Fin 3) (Fin 3) ℝ, Uᵀ * U = 1 ∧ U.det = 1 ∧ P * U = Q := by
  constructor
  · rintro ⟨he,h⟩
    exact ⟨_,hp.transition hq he,h,hq.change he⟩
  rintro ⟨U,hu,hd,rfl⟩
  constructor
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc P,
      _root_.mul_eq_one_comm.mp hu,Matrix.mul_one]
  rw [← Matrix.mul_assoc,show Pᵀ * P = 1 from hp,Matrix.one_mul,hd]

end ThreePlane
end
end PolarHeat
