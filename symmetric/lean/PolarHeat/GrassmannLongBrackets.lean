/-
The symmetric and antisymmetric off-diagonal units rotate at the difference and sum of the angles.
-/
import PolarHeat.GrassmannRowBrackets

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

variable (x : plane s)

theorem mixed_square (i j : Fin 3) :
    ⁅x.val.val,⁅x.val.val,horizontal (Sum.inl i : Row s) j⁆⁆ =
      -((angle x i^2 + angle x j^2) • horizontal (Sum.inl i : Row s) j) +
        (2*angle x i*angle x j) • horizontal (Sum.inl j : Row s) i := by
  rw [Bracket.flip,bracket_mixed,Bracket.add_left,Bracket.smul_left,Bracket.smul_left,
    mixed_row,mixed_column]
  module

theorem difference_square (i j : Fin 3) :
    let v := horizontal (Sum.inl i : Row s) j + horizontal (Sum.inl j : Row s) i
    ⁅x.val.val,⁅x.val.val,v⁆⁆ = -((angle x i - angle x j)^2 • v) := by
  dsimp only
  rw [Bracket.add_right,Bracket.add_right,mixed_square,mixed_square]
  module

theorem sum_square (i j : Fin 3) :
    let v := horizontal (Sum.inl i : Row s) j - horizontal (Sum.inl j : Row s) i
    ⁅x.val.val,⁅x.val.val,v⁆⁆ = -((angle x i + angle x j)^2 • v) := by
  dsimp only
  rw [Bracket.sub_right,Bracket.sub_right,mixed_square,mixed_square]
  module

end Flat

end
end PolarHeat.ThreePlane
