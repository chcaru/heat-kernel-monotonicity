/-
Conjugation by a symmetric involution preserves rotations and intertwines the exponential.
-/
import PolarHeat.TwistedRestricted

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
namespace Twist
variable {r : Twist S}

structure Mirror (D : Mat ι) : Prop where
  self : Dᵀ = D
  square : D * D = 1

def conjugate (D A : Mat ι) := D * A * D

namespace Mirror
variable (h : Mirror D)
include h

theorem twice (A : Mat ι) : conjugate D (conjugate D A) = A := by
  simp only [conjugate,← Matrix.mul_assoc,h.square,Matrix.one_mul]
  rw [Matrix.mul_assoc,h.square,Matrix.mul_one]

theorem transpose (A : Mat ι) : (conjugate D A)ᵀ = conjugate D Aᵀ := by
  rw [conjugate,conjugate,transpose_mul,transpose_mul,h.self,Matrix.mul_assoc]

theorem mult (A B : Mat ι) : conjugate D (A*B) = conjugate D A * conjugate D B := by
  simp only [conjugate,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ D D,h.square,Matrix.mul_one]

theorem preserve (x : SO ι) : conjugate D x.val ∈ specialOrthogonalGroup ι ℝ := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_,?_⟩
  · rw [h.transpose,← h.mult,right_inverse,conjugate,Matrix.mul_one,h.square]
  rw [conjugate,det_mul,det_mul,(mem_specialOrthogonalGroup_iff.mp x.property).2,mul_one,
    ← det_mul,h.square,det_one]

theorem exponential (A : Mat ι) : conjugate D (exp A) = exp (conjugate D A) := by
  have he : SemiconjBy D A (conjugate D A) := by
    rw [SemiconjBy,conjugate,Matrix.mul_assoc _ D D,h.square,Matrix.mul_one]
  rw [conjugate,he.exp_right.eq,Matrix.mul_assoc,h.square,Matrix.mul_one]

end Mirror

end Twist

end
end PolarHeat.RotationGroup
