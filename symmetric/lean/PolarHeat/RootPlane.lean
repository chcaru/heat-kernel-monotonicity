/-
Transport an infinitesimal rotation along the flat by an exact two-dimensional sine and cosine formula.
-/
import PolarHeat.RootInfinitesimal
import PolarHeat.AdjointRotation
import PolarHeat.MatrixTravel

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] (i : M.Root F)

variable {z : T} (hz : z ∈ M.joint i.1)

open Real
include hz

theorem transported_generator (v : F) :
    star (M.travel v) * M.rotationGen h i z * M.travel v =
      cos ⟪M.weight h i,v⟫ • M.rotationGen h i z +
        sin ⟪M.weight h i,v⟫ • M.P z := by
  let a := ⟪M.weight h i,v⟫
  have hb : ⁅M.P v,M.rotationGen h i z⁆ = a • (-M.P z) := by
    rw [Bracket.flip,M.generator_bracket h i hz v,smul_neg]
  have hc : ⁅M.P v,-M.P z⁆ = -(a • M.rotationGen h i z) := by
    rw [Bracket.neg_right,M.root_bracket h i hz v]
  have he := plane hb hc (-1)
  rw [neg_neg,← M.inverse_flow (M.mem v) 1,finish,neg_one_mul,cos_neg,sin_neg,
    neg_smul,smul_neg,neg_neg] at he
  exact he

theorem generator_endpoint (v : F) :
    M.rotationGen h i z (M.point v) =
      sin ⟪M.weight h i,v⟫ • M.travel v (M.P z M.o) := by
  have he := DFunLike.congr_fun (M.transported_generator h i hz v) M.o
  rw [mul_apply_eq_comp,mul_apply_eq_comp,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,(M.rotation_mem h i z).2,smul_zero,zero_add] at he
  have hi := congrArg (M.travel v) he
  rw [← mul_apply_eq_comp (M.travel v) (star (M.travel v)),(M.unitary (M.travel_mem v)).1,
    map_smul] at hi
  exact hi

end SymmetricPair
end
end PolarHeat
