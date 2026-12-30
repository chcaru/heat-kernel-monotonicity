/-
Control every normalizer element by those in smaller connected stabilizers, using a covering of the moving sphere.
-/
import PolarHeat.MovingFrames
import PolarHeat.NormalizerCriterion
import PolarHeat.SliceDimensions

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

theorem turn (a : s.Domain) (U : H →L[ℝ] H) (hu : U ∈ (s.frames h).N.carrier) :
    ∃ b, (s.frames h).Link a b U := by
  have hn : U ∈ (s.group.normalizer F).carrier := hu
  have hm := (s.group.normalizer F).inv hn
  have hv := s.vec_mem a
  have hw := s.group.normal_sub hn
  have he : M.action (star U) (s.vec a) ∈ s.crossSection :=
    ⟨s.group.normal_map hm hv.1,s.moved_orthogonal (s.group.inv hw) hv.2⟩
  let x : sphere (0:s.crossSection) 1 := ⟨⟨_,he⟩,by
    rw [mem_sphere,dist_zero_right]
    exact (M.action_norm (s.group.subset (s.group.inv hw)) _).trans (s.vec_norm _)⟩
  let b : s.Domain := (⟨s.op a * U,s.group.mul (s.op_mem a) hw⟩,x)
  have hb : s.proj a = s.proj b := by
    apply Subtype.ext
    apply Subtype.ext
    change M.action (s.op a) (s.vec a) = M.action (s.op a * U) (M.action (star U) (s.vec a))
    rw [s.group.act_mul (s.op_mem a) hw,s.group.redo hw]
  exact ⟨b,hb,hu,1,((s.frames h).stab _).one,by
    change star (s.op a) * 1 * (s.op a * U) = U
    rw [mul_one,← mul_assoc,s.group.left (s.op_mem a),one_mul]⟩

omit [FiniteDimensional ℝ T] in
lemma connected_domain (hd : 1 < finrank ℝ s.crossSection) : ConnectedSpace s.Domain := by
  haveI := isConnected_iff_connectedSpace.mp
    (show IsConnected s.group.carrier from ⟨⟨1,s.group.one⟩,s.conn⟩)
  haveI := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (one_lt_rank_of_one_lt_finrank hd) 0 zero_le_one)
  exact inferInstanceAs (ConnectedSpace (s.group.carrier × sphere (0:s.crossSection) 1))

theorem normalizer_induction [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]
    (hd : 1 < finrank ℝ s.crossSection) (D : M.Isotropy)
    (hc : IsCompact ((s.group.normalizer F).carrier \ D.carrier))
    (hs : ∀ (v : F), (v:T) ∈ s.crossSection → (v:T) ≠ 0 →
      ((s.restrict h v).group.normalizer F).carrier ⊆ D.carrier) :
    (s.group.normalizer F).carrier ⊆ D.carrier := by
  haveI := isCompact_iff_compactSpace.mp s.group.compact
  haveI := s.connected_domain hd
  haveI : CompactSpace (sphere (0:s.crossSection) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  haveI : CompactSpace s.Domain := inferInstanceAs
    (CompactSpace (s.group.carrier × sphere (0:s.crossSection) 1))
  have hm := s.dimension_gap h (by omega)
  refine (s.frames h).subgroup_all D hc ?_ (s.onto h) (s.turn h) (sphere_sections (by omega))
  intro a U hu
  apply hs ⟨_,(s.vec_mem a).1⟩ (s.vec_mem a) (norm_ne_zero_iff.mp (by rw [s.vec_norm];norm_num))
  exact ⟨s.self_at h a hu,hu.normal.2⟩
end Slice
end SymmetricPair
end
end PolarHeat
