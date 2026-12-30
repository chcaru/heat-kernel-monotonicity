/-
An open subgroup tests the displacement of all flat logarithms of the fixed point.
-/
import PolarHeat.CompactRestrictions
import PolarHeat.RankOneSlice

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

variable [FiniteDimensional ℝ T] (h : M.Flat F)
include s h

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

def shiftTest (Q : Submodule ℤ F) (U : H →L[ℝ] H) : Prop :=
  ∀ a : F, M.point a = y → ∀ b : F, M.action U a = b → b-a ∈ Q

def shortShifts (Q : Submodule ℤ F) : M.Isotropy where
  carrier := {U ∈ (s.group.normalizer F).carrier | shiftTest (M := M) (y := y) Q U}
  subset := fun _ hu => (s.group.normalizer F).subset hu.1
  compact := by
    refine s.group.compact_predicate h _ ?_
    intro U hu V hv he k a ha b hb
    exact k a ha b ((he a).trans hb)
  one := by
    refine ⟨(s.group.normalizer F).one,?_⟩
    intro a _ b hb
    rw [M.action_one] at hb
    rw [Subtype.ext hb,sub_self]
    exact Q.zero_mem
  mul := by
    rintro U V ⟨hu,ku⟩ ⟨hv,kv⟩
    refine ⟨(s.group.normalizer F).mul hu hv,?_⟩
    intro a ha c hc
    let b := s.group.onFlat hv a
    have hb : M.point b = y := by
      change M.point (M.action V a) = y
      rw [M.point_action (s.group.subset hv.1),ha,s.fixes V hv.1]
    rw [s.group.act_mul hu.1 hv.1] at hc
    rw [← sub_add_sub_cancel c b a]
    exact Q.add_mem (ku b hb c hc) (kv a ha b rfl)
  inv := by
    rintro U ⟨hu,ku⟩
    refine ⟨(s.group.normalizer F).inv hu,?_⟩
    intro a ha b hb
    have he : M.point b = y := by
      rw [← hb,M.point_action (s.group.subset (s.group.inv hu.1)),ha,
        s.fixes _ (s.group.inv hu.1)]
    rw [← neg_sub]
    exact Q.neg_mem (ku b he a (by rw [← hb,s.group.redo hu.1]))

theorem other_shifts (Q : Submodule ℤ F) :
    IsCompact ((s.group.normalizer F).carrier \ (s.shortShifts h Q).carrier) := by
  change IsCompact {U ∈ (s.group.normalizer F).carrier | U ∉ (s.shortShifts h Q).carrier}
  refine s.group.compact_predicate h _ ?_
  intro U hu V hv he k m
  exact k ⟨hu,fun a ha b hb => m.2 a ha b ((he a).symm.trans hb)⟩
end Slice
end SymmetricPair
end
end PolarHeat
