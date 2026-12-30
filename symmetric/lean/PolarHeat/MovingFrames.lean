/-
Frame changes over the sphere and the smaller stabilizer of a self-link.
-/
import PolarHeat.PolarSphere
import PolarHeat.LinkQuotient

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
variable [FiniteDimensional ℝ T] (h : M.Flat F)

include h in
theorem compare (a b : s.Domain) (he : s.proj a = s.proj b) :
    ∃ W ∈ (s.group.atVector (s.proj a).val.val).carrier,
      star (s.op a) * W * s.op b ∈ (s.group.normalizer F).carrier := by
  have ha := s.op_mem a
  have hb := s.op_mem b
  have he' : M.action (s.op a) (s.vec a) = M.action (s.op b) (s.vec b) :=
    congrArg (fun z : s.Target => z.val.val) he
  have hh : M.action (star (s.op a) * s.op b) (s.vec b) = s.vec a := by
    rw [s.group.act_mul (s.group.inv ha) hb,← he',s.group.undo ha]
  obtain ⟨U,hu,hn⟩ := s.linear_adjust h (s.group.mul (s.group.inv ha) hb)
    (s.vec_mem a).1 (s.vec_mem b).1 hh
  refine ⟨_,s.group.conjugate ha hu rfl,?_⟩
  rw [← mul_assoc,← mul_assoc,s.group.left ha,one_mul,mul_assoc]
  exact hn

def frames (h : M.Flat F) : M.Frames s.Domain s.Target where
  proj := s.proj
  cont := s.cont_proj
  g := s.op
  continuous := s.cont_op
  mem a := s.group.subset (s.op_mem a)
  stab x := s.group.atVector x.val.val
  N := s.group.normalizer F
  graph := by
    haveI := isCompact_iff_compactSpace.mp s.group.compact
    haveI : CompactSpace (sphere (0:s.crossSection) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    haveI : CompactSpace s.Domain := inferInstanceAs
      (CompactSpace (s.group.carrier × sphere (0:s.crossSection) 1))
    exact s.group.vector_graph (X := s.Domain × s.Domain)
      (u := fun z => (s.proj z.1).val.val)
      (((s.cont_proj.comp (continuous_fst (Y := s.Domain))).subtype_val).subtype_val)
  compare := s.compare h

theorem self_at (a : s.Domain) (hu : (s.frames h).Link a a U) :
    U ∈ (s.group.atVector (s.vec a)).carrier := by
  obtain ⟨_,_,W,hw,rfl⟩ := hu
  have hh : M.action (star (s.op a)) (s.proj a).val.val = s.vec a :=
    s.group.undo (s.op_mem a) _
  have he := s.group.conjugate (s.group.inv (s.op_mem a)) hw hh
  rw [star_star] at he
  exact he
end Slice
end SymmetricPair
end
end PolarHeat
