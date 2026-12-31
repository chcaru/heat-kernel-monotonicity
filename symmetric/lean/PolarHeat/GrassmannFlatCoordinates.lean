/-
Express the diagonal subspace in turns and in ambient matrix angles.
-/
import PolarHeat.GrassmannFlatAxes

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

def coord (x : plane s) (i : Fin 3) := entry size (axis s) x i
def angle (x : plane s) (i : Fin 3) := 2*π * coord x i

theorem decompose (x : plane s) : x = ∑ i, coord x i • axis s i := by
  apply (chart s).ext
  intro i
  simp only [coord,ClassicalType.entry,inner_sum,real_inner_smul_right,(chart s).dual]
  simp

theorem as_sum (x : plane s) :
    x.val.val = ∑ i, angle x i • horizontal (Sum.inl i : Row s) i := by
  have he := congrArg (fun y : plane s => y.val.val) (decompose x)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at he
  refine he.trans (sum_congr rfl fun i _ => ?_)
  change coord x i • ((2*π) • (basisVector (Sum.inl i : Row s) i).val) = _
  rw [basisVector_val,smul_smul,mul_comm]
  rfl

theorem as_block (x : plane s) : x.val.val = block (axes s (angle x)) := by
  rw [as_sum]
  change _ = blockMap s _
  have he : axes s (angle x) =
      ∑ i, angle x i • (single (Sum.inl i) i 1 : Tangent s) := by
    ext p i
    rw [Matrix.sum_apply,sum_eq_single i]
    · simp [axes,single_apply,eq_comm]
    · intro j _ h
      simp [h]
    simp
  rw [he,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (angle x i • ·) (block_single _ _).symm

end Flat

end
end PolarHeat.ThreePlane
