/-
Commuting two infinitesimal row turns produces the rotation in the outer plane.
-/
import PolarHeat.CoordinateTurn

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
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {ι κ : Type} {D : ι → κ → T} {p q l r : ι}

variable {M}

theorem Turn.chain (a : M.Turn D p q A) (b : M.Turn D q r B) (h : p ≠ r) :
    M.Turn D p r ⁅B,A⁆ := by
  refine ⟨h,M.k_bracket b.mem a.mem,fun i => ?_,fun i => ?_,fun {l} g k i => ?_⟩
  · rw [M.ad_bracket b.mem a.mem,a.from_left,b.from_left,b.other a.ne h,map_zero,sub_zero]
  · rw [M.ad_bracket b.mem a.mem,a.other h.symm b.ne.symm,map_zero,b.from_right,map_neg,
      a.from_right,neg_neg,zero_sub]
  rw [M.ad_bracket b.mem a.mem]
  by_cases e : l = q
  · subst l
    rw [a.from_right,map_neg,b.other a.ne h,neg_zero,b.from_left,a.other h.symm b.ne.symm,
      sub_zero]
  rw [a.other g e,b.other e k,map_zero,map_zero,sub_zero]

end SymmetricPair
end
end PolarHeat
