/-
The embedded unoriented orbit has period lattice Z cubed.
-/
import PolarHeat.GrassmannRotationColumns
import PolarHeat.SignedWeights

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open CartanMatrix MatrixFlow

lemma rotation_return (x : plane s) :
    exp x.val.val = 1 ↔ ∀ i, cos (angle x i) = 1 := by
  constructor
  · intro he i
    have hu := congrArg (fun y : EuclideanSpace ℝ (Index s) => y (top s i)) (first x i).symm
    simpa [he,unit_apply,top,bottom] using hu
  intro h
  have g (i) : sin (angle x i) = 0 := by
    have hu := sin_sq_add_cos_sq (angle x i)
    rw [h] at hu
    nlinarith
  have he (i : Index s) : oper (Index s) (exp x.val.val) (unit i) = unit i := by
    rcases i with i|i|i
    · simpa only [h,g,one_smul,zero_smul,add_zero] using first x i
    · simpa only [h,g,one_smul,zero_smul,sub_zero] using second x i
    exact fixed x i
  ext i j
  rw [← oper_apply (exp x.val.val) i j,he,unit_apply,Matrix.one_apply]

theorem periods (s : ℕ) (x : plane s) : exp x.val.val = 1 ↔ x ∈ cube (axis s) := by
  have ha (i) : cos (angle x i) = 1 ↔ ∃ b : ℤ, coord x i = b := by
    rw [Real.cos_eq_one_iff,angle]
    apply exists_congr
    intro b
    rw [mul_comm (b : ℝ),mul_right_inj' (by positivity : 2 * Real.pi ≠ 0),eq_comm]
  rw [rotation_return]
  simp only [ha]
  exact ⟨(chart s).cube_of,fun h i => (chart s).cube_entry h i⟩

end Flat

end
end PolarHeat.ThreePlane
