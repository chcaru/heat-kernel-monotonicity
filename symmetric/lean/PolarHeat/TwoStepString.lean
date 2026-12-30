/-
Clifford relation on a two-step root string, deduced directly from the matrix Lie brackets.
-/
import PolarHeat.AbsentFrequencies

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

/-- A two-step root string parallel to a with no double of a. -/
structure StringStep (a b : F) : Prop where
  left : a ≠ 0
  right : b ≠ 0
  next : a-b ≠ 0
  absent : M.Missing (a+b)
  beyond : M.Missing (a+(a-b))
  twice : M.Missing (a+a)
  angle : ⟪b,a⟫ ≠ 0

namespace StringStep
variable {M} (r : M.StringStep a b) (h : M.Flat F)
include r

theorem into (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b) :
    M.spin a u v ∈ M.rootSpace (a-b) :=
  M.spin_mem r.left r.right hu hv r.absent

include h in
theorem identity (hu : u ∈ M.rootSpace a) (hw : w ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b) :
    ⁅M.P u,M.P (M.spin a w v)⁆ + ⁅M.P w,M.P (M.spin a u v)⁆ =
    (⟪u,w⟫ * ⟪b,a⟫) • M.gen b v := by
  rw [← M.gen_pair r.left r.next hu (r.into hw hv) r.beyond,
    M.gen_transition r.left r.right hw hv r.absent r.next,Bracket.neg_right,
    M.ad_derive (M.gen_mem ..)]
  change -(⁅M.P (M.spin a u w),M.P v⁆ + ⁅M.P w,M.P (M.spin a u v)⁆) + _ = _
  rw [M.same_spin r.left hu hw r.twice h,map_smul,Bracket.smul_left,
    M.flat_gen r.right hv]
  module

theorem second (hu : u ∈ M.rootSpace a) (hw : w ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b) :
    ⁅⁅M.P u,M.P (M.spin a w v)⁆,M.P (rescaled b)⁆ =
      -M.P (M.spin a u (M.spin a w v)) := by
  rw [← M.P_ad (M.bracket_mem ..),
    M.mixed_action r.left r.next hu (r.into hw hv) r.beyond,sub_sub_cancel,
    dual_pair r.right,neg_one_smul,map_neg]

include h in
theorem clifford (hu : u ∈ M.rootSpace a) (hw : w ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b) :
    M.spin a u (M.spin a w v) + M.spin a w (M.spin a u v) =
      -(⟪u,w⟫ * ⟪b,a⟫) • v := by
  have he := congrArg (fun A => ⁅A,M.P (rescaled b)⁆) (r.identity h hu hw hv)
  rw [Bracket.add_left,r.second hu hw hv,r.second hw hu hv,Bracket.smul_left,
    M.gen_flat r.right hv,dual_pair r.right,one_smul] at he
  apply M.inj
  rw [map_add,map_smul,neg_smul,← he]
  abel
end StringStep
end SymmetricPair
end
end PolarHeat
