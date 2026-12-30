/-
The determinant of the first block gives the orientation character and the usual oriented-plane relation.
-/
import PolarHeat.OrientedFrameSign
import PolarHeat.GrassmannProjectionCriterion

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (e : T ≃ₗ[ℝ] Tangent s)

variable {A B : Op (Space s)}

omit [FiniteDimensional ℝ T] in
lemma sign_product (A : Op (Space s)) (hb : B ∈ unitary (Op (Space s)))
    (he : frame B * (frame B)ᵀ = first s * (first s)ᵀ) :
    sign (A*B) = sign A * sign B := by
  have hm : frame (A*B) = mat A * frame B := by
    rw [frame,frame,mat_mul,Matrix.mul_assoc]
  rw [sign,sign,sign,← Matrix.det_mul,Matrix.mul_assoc,show frame A = mat A * first s from rfl,Matrix.mul_assoc (mat A),
    (frame_stiefel hb).change he.symm,hm]

def orientation : (system e).Orientation where
  sign := sign
  continuous := sign_continuous s
  one := sign_one s
  value ha h := sign_unit ha (stabilized e ha h)
  mul _ hb _ h := sign_product _ hb (stabilized e hb h)

theorem same_frame (ha : A ∈ unitary (Op (Space s))) (hb : B ∈ unitary (Op (Space s))) :
    (orientation e).Same A B ↔ Same (frame A) (frame B) := by
  rw [Same,← mirror_eq e ha hb,← sign_relative]
  exact ⟨fun h => ⟨h.mirror,h.positive⟩,fun h => ⟨ha,hb,h.1,h.2⟩⟩

end ThreePlane
end
end PolarHeat
