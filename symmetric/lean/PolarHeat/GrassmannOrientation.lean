/-
Projectors and exterior coordinates together separate oriented three-planes.
-/
import PolarHeat.RotationOrthogonal

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

attribute [local instance] frobenius

variable {A B : Frame}

def Same (A B : Frame) := ∃ C ∈ specialOrthogonalGroup Three ℝ, A * C = B

theorem oriented (_h : Stiefel A) (k : Stiefel B) :
    Same A B ↔ project A = project B ∧ plucker A = plucker B := by
  constructor
  · rintro ⟨C,hc,rfl⟩
    obtain ⟨ho,hd⟩ := mem_specialOrthogonalGroup_iff.mp hc
    constructor
    · unfold project
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C,
        (mem_orthogonalGroup_iff _ _).mp ho,Matrix.one_mul]
    · apply WithLp.ofLp_injective
      change wedge A = wedge (A*C)
      ext S
      rw [wedge_mul,hd,mul_one]
  rintro ⟨he,hp⟩
  have ha : A * (Aᵀ * B) = B := by rw [← Matrix.mul_assoc,← project,he,k.fix]
  refine ⟨Aᵀ * B,mem_specialOrthogonalGroup_iff.mpr ⟨?_,?_⟩,ha⟩
  · rw [mem_orthogonalGroup_iff',transpose_mul,transpose_transpose,
      Matrix.mul_assoc,ha,k]
  rw [← inner_plucker,hp,real_inner_self_eq_norm_sq,k.unit]

theorem separates (h : Stiefel A) : ¬Same A (-A) := by
  intro hs
  have he := ((oriented h h.reverse).mp hs).2
  have hn := congrArg (fun x : W => ⟪x,plucker A⟫) he
  change ⟪plucker A,plucker A⟫ = ⟪plucker (-A),plucker A⟫ at hn
  rw [inner_plucker,inner_plucker] at hn
  change (Aᵀ * A).det = P (-A) A at hn
  rw [(reversal _ _).1,P,h,det_one] at hn
  norm_num at hn

end
end PolarHeat.Grassmann
