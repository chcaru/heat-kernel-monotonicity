/-
Simultaneous rotation in the three distinguished planes commutes. Compute the first brackets with short and mixed directions.
-/
import PolarHeat.GrassmannRotationPeriods
import PolarHeat.BracketSums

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

theorem bracket_axis (i : Fin 3) :
    ⁅x.val.val,horizontal (Sum.inl i : Row s) i⁆ = 0 := by
  rw [as_sum,Bracket.sum_left]
  apply sum_eq_zero
  intro j _
  rw [Bracket.smul_left]
  by_cases h : j = i
  · subst j
    rw [Bracket.self,smul_zero]
  simp [horizontal_bracket,h]

theorem commute (y : plane s) : Commute x.val.val y.val.val := by
  apply sub_eq_zero.mp
  change ⁅x.val.val,y.val.val⁆ = 0
  rw [as_sum y,Bracket.sum_right]
  simp only [Bracket.smul_right,bracket_axis,smul_zero,sum_const_zero]

theorem bracket_short (a : Fin s) (i : Fin 3) :
    ⁅x.val.val,horizontal (.inr a) i⁆ = angle x i • row (.inl i) (.inr a) := by
  rw [as_sum,Bracket.sum_left,sum_eq_single i]
  · simp [Bracket.smul_left,horizontal_bracket]
  · intro j _ hj
    simp [Bracket.smul_left,horizontal_bracket,hj]
  simp

theorem bracket_mixed (i j : Fin 3) :
    ⁅x.val.val,horizontal (Sum.inl i : Row s) j⁆ =
      angle x j • row (.inl j) (.inl i) + angle x i • column s i j := by
  rw [as_sum,Bracket.sum_left]
  simp only [Bracket.smul_left,horizontal_bracket,Sum.inl.injEq,smul_add,sum_add_distrib,
    smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true]

end Flat

end
end PolarHeat.ThreePlane
