/-
Second brackets with rotations of rows and columns.
-/
import PolarHeat.GrassmannAxisBrackets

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

theorem short_row (a : Fin s) (i : Fin 3) :
    ⁅row (.inl i) (.inr a),x.val.val⁆ = angle x i • horizontal (.inr a) i := by
  rw [as_sum,Bracket.sum_right,sum_eq_single i]
  · simp [Bracket.smul_right,row_bracket]
  · intro j _ hj
    simp [Bracket.smul_right,row_bracket,hj.symm]
  simp

theorem mixed_row (i j : Fin 3) :
    ⁅row (s := s) (.inl i) (.inl j),x.val.val⁆ =
      angle x i • horizontal (.inl j) i - angle x j • horizontal (.inl i) j := by
  rw [as_sum,Bracket.sum_right]
  simp only [Bracket.smul_right,row_bracket,Sum.inl.injEq,smul_sub,sum_sub_distrib,
    smul_ite,smul_zero,sum_ite_eq,mem_univ,if_true]

theorem mixed_column (i j : Fin 3) :
    ⁅column s i j,x.val.val⁆ =
      angle x i • horizontal (.inl i) j - angle x j • horizontal (.inl j) i := by
  rw [as_sum,Bracket.sum_right]
  simp only [Bracket.smul_right,column_bracket,smul_sub,sum_sub_distrib,
    smul_ite,smul_zero,sum_ite_eq,mem_univ,if_true]

theorem short_square (a : Fin s) (i : Fin 3) :
    ⁅x.val.val,⁅x.val.val,horizontal (.inr a) i⁆⁆ =
      -((angle x i)^2 • horizontal (.inr a) i) := by
  rw [Bracket.flip,bracket_short,Bracket.smul_left,short_row,smul_smul,sq]

end Flat

end
end PolarHeat.ThreePlane
