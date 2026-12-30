/-
The moving sphere is the image of the connected rotation group times the unit sphere in the section.
-/
import PolarHeat.MovingDirections
import PolarHeat.SphereSections

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M}
namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F y)

open Metric
variable (h : M.Flat F)

abbrev Domain := s.group.carrier × sphere (0:s.crossSection) 1
abbrev Target := sphere (0:s.moving) 1
def vec (a : s.Domain) : T := a.2.val.val
def op (a : s.Domain) : H →L[ℝ] H := a.1.val
def proj (a : s.Domain) : s.Target :=
  ⟨⟨M.action (s.op a) (s.vec a),s.moved a.1.2 (s.cross_le a.2.val.2)⟩,by
    rw [mem_sphere,dist_zero_right]
    exact (M.action_norm (s.group.subset a.1.2) _).trans
      (show ‖a.2.val‖ = 1 from by simp)⟩

theorem cont_op : Continuous s.op :=
  continuous_subtype_val.comp continuous_fst

theorem cont_proj : Continuous s.proj :=
  ((M.action_cont.comp (s.cont_op.prodMk
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _

include h in
theorem onto [FiniteDimensional ℝ T] : Function.Surjective s.proj := by
  intro x
  obtain ⟨U,hu,hm⟩ := s.rotate_into h x.val.2
  have hn : ‖M.action U x.val.val‖ = 1 :=
    (M.action_norm (s.group.subset hu) _).trans (show ‖x.val‖ = 1 by simp)
  refine ⟨(⟨star U,s.group.inv hu⟩,⟨⟨_,hm⟩,?_⟩),Subtype.ext (Subtype.ext (s.group.undo hu _))⟩
  rw [mem_sphere,dist_zero_right]
  exact hn

theorem op_mem (a : s.Domain) : s.op a ∈ s.group.carrier := a.1.2
theorem vec_mem (a : s.Domain) : s.vec a ∈ s.crossSection := a.2.val.2
theorem vec_norm (a : s.Domain) : ‖s.vec a‖ = 1 := (show ‖a.2.val‖ = 1 by simp)
end Slice
end SymmetricPair
end
end PolarHeat
